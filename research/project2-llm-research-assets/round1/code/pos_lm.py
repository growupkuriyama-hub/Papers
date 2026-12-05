#!/usr/bin/env python3
"""POS protocol: tiny autoregressive LMs trained only on the positive sample K^pi
(words of X_{2,4}: BOS a_0..a_3 b_0..b_3 EOS, position-specific letters).
After training, score log p of all 16 valid words and of 16*15 slot-mismatched invalid words.

Architectures: 'tf'   decoder-only Transformer, global causal attention, learned abs. positions
               'tfw2' same but causal attention window of 2 previous tokens (local)
               'gru'  single-layer GRU
Usage: python pos_lm.py --arch tf --rows 10,13 --seeds 0-4 --steps 300 --out ../results/raw/x.jsonl
"""
import argparse, json, math, time, sys, os
import torch, torch.nn as nn, torch.nn.functional as F
sys.path.insert(0, os.path.dirname(__file__))
from ofet_audit_v32 import PAPER_ROWS, PERMS, transform_sample

R = 4
VOC = {'BOS': 0, 'EOS': 1}
for j in range(R):
    for v in (0, 1):
        VOC[f'a{j}{v}'] = len(VOC)
for j in range(R):
    for v in (0, 1):
        VOC[f'b{j}{v}'] = len(VOC)
V = len(VOC); T = 2 * R + 2


def word_ids(abits, bbits):
    return [0] + [VOC[f'a{j}{abits[j]}'] for j in range(R)] + [VOC[f'b{j}{bbits[j]}'] for j in range(R)] + [1]


def bits(v):
    return [(v >> j) & 1 for j in range(R)]


class TF(nn.Module):
    def __init__(self, d=64, L=2, H=4, window=None):
        super().__init__()
        self.emb = nn.Embedding(V, d); self.pos = nn.Embedding(T, d)
        layer = nn.TransformerEncoderLayer(d, H, 4 * d, dropout=0.0, batch_first=True, norm_first=True)
        self.enc = nn.TransformerEncoder(layer, L, enable_nested_tensor=False)
        self.ln = nn.LayerNorm(d); self.out = nn.Linear(d, V)
        m = torch.full((T - 1, T - 1), float('-inf'))
        for i in range(T - 1):
            lo = 0 if window is None else max(0, i - window)
            m[i, lo:i + 1] = 0.0
        self.register_buffer('mask', m)

    def forward(self, x):
        n = x.shape[1]
        h = self.emb(x) + self.pos(torch.arange(n))[None]
        h = self.enc(h, mask=self.mask[:n, :n])
        return self.out(self.ln(h))


class GRU(nn.Module):
    def __init__(self, d=64):
        super().__init__()
        self.emb = nn.Embedding(V, d); self.rnn = nn.GRU(d, d, batch_first=True); self.out = nn.Linear(d, V)

    def forward(self, x):
        h, _ = self.rnn(self.emb(x)); return self.out(h)


def make(arch):
    if arch == 'tf': return TF()
    if arch == 'tfw2': return TF(window=2)
    if arch == 'gru': return GRU()
    raise ValueError(arch)


def seqlogp(model, seqs):
    x = torch.tensor(seqs)
    with torch.no_grad():
        lp = F.log_softmax(model(x[:, :-1]), -1)
        tok = lp.gather(-1, x[:, 1:, None])[..., 0]
    return tok  # (B, T-1)


def run(arch, sample, seed, steps, lr, wd, ckpts):
    torch.manual_seed(seed)
    model = make(arch)
    nparams = sum(p.numel() for p in model.parameters())
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=wd)
    train = torch.tensor([word_ids(bits(v), bits(v)) for v in sample])
    valid = [word_ids(bits(v), bits(v)) for v in range(16)]
    invalid_pairs = [(a, b) for a in range(16) for b in range(16) if a != b]
    invalid = [word_ids(bits(a), bits(b)) for a, b in invalid_pairs]
    outs = {}
    for step in range(1, steps + 1):
        model.train()
        logits = model(train[:, :-1])
        loss = F.cross_entropy(logits.reshape(-1, V), train[:, 1:].reshape(-1))
        opt.zero_grad(); loss.backward(); opt.step()
        if step in ckpts:
            model.eval()
            tv = seqlogp(model, valid); ti = seqlogp(model, invalid)
            outs[step] = dict(train_loss=float(loss),
                              valid_lp=tv.sum(1).tolist(), valid_lp_ahalf=tv[:, :R].sum(1).tolist(),
                              valid_lp_bhalf=tv[:, R:].sum(1).tolist(),
                              invalid_lp_mean=float(ti.sum(1).mean()),
                              invalid_lp_max=float(ti.sum(1).max()))
    return nparams, outs


def parse_range(s):
    out = []
    for part in s.split(','):
        if '-' in part:
            a, b = part.split('-'); out += list(range(int(a), int(b) + 1))
        else:
            out.append(int(part))
    return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--arch', default='tf'); ap.add_argument('--rows', default='1-13')
    ap.add_argument('--seeds', default='0-4'); ap.add_argument('--steps', type=int, default=300)
    ap.add_argument('--lr', type=float, default=1e-3); ap.add_argument('--wd', type=float, default=0.01)
    ap.add_argument('--ckpts', default='100,300'); ap.add_argument('--perms', default='all')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    torch.set_num_threads(1)
    ckpts = set(parse_range(a.ckpts))
    rows = parse_range(a.rows); seeds = parse_range(a.seeds)
    perms = PERMS if a.perms == 'all' else [tuple(int(c) for c in p) for p in a.perms.split(',')]
    with open(a.out, 'a') as fh:
        for ri in rows:
            for p in perms:
                s = transform_sample(PAPER_ROWS[ri - 1], p)
                for seed in seeds:
                    t0 = time.time()
                    npar, outs = run(a.arch, s, seed, a.steps, a.lr, a.wd, ckpts)
                    fh.write(json.dumps(dict(arch=a.arch, row=ri, perm=''.join(map(str, p)), seed=seed,
                                             sample=list(s), nparams=npar, steps=a.steps, lr=a.lr, wd=a.wd,
                                             secs=round(time.time() - t0, 3), ckpt=outs)) + '\n')
                    fh.flush()
