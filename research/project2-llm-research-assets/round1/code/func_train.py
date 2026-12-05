#!/usr/bin/env python3
"""FUNC-overlap protocol training/eval.  Input: x1 x2 x3 (group-element tokens) -> predict y=x1*x2*x3.
Reports accuracy by coverage class (L/P/U) for restricted index sets {12},{23} (primary) and all I (secondary).
Usage: python func_train.py --group A5 --frac 0.02 --seed 0 --arch tf --steps 4000 --out ../results/raw/func.jsonl"""
import argparse, json, time, sys, os, math
import torch, torch.nn as nn, torch.nn.functional as F
sys.path.insert(0, os.path.dirname(__file__))
from func_overlap_data import sym_group, alt_group, split, ALL_I


class TF(nn.Module):
    def __init__(self, n, d=128, L=2, H=4):
        super().__init__()
        self.emb = nn.Embedding(n + 1, d); self.pos = nn.Embedding(4, d)
        layer = nn.TransformerEncoderLayer(d, H, 4 * d, dropout=0.0, batch_first=True, norm_first=True)
        self.enc = nn.TransformerEncoder(layer, L, enable_nested_tensor=False)
        self.ln = nn.LayerNorm(d); self.out = nn.Linear(d, n)
        self.register_buffer('mask', torch.triu(torch.full((4, 4), float('-inf')), 1))
        self.sep = n

    def forward(self, x):  # x: (B,3)
        x = torch.cat([x, torch.full((x.shape[0], 1), self.sep)], 1)
        h = self.emb(x) + self.pos(torch.arange(4))[None]
        h = self.enc(h, mask=self.mask)
        return self.out(self.ln(h[:, -1]))


class GRUm(nn.Module):
    def __init__(self, n, d=128):
        super().__init__()
        self.emb = nn.Embedding(n + 1, d); self.rnn = nn.GRU(d, d, batch_first=True, num_layers=2); self.out = nn.Linear(d, n); self.sep = n

    def forward(self, x):
        x = torch.cat([x, torch.full((x.shape[0], 1), self.sep)], 1)
        h, _ = self.rnn(self.emb(x)); return self.out(h[:, -1])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--group', default='A5'); ap.add_argument('--frac', type=float, default=0.02)
    ap.add_argument('--seed', type=int, default=0); ap.add_argument('--arch', default='tf')
    ap.add_argument('--steps', type=int, default=4000); ap.add_argument('--bs', type=int, default=256)
    ap.add_argument('--lr', type=float, default=1e-3); ap.add_argument('--wd', type=float, default=0.1)
    ap.add_argument('--evalsteps', default='1000,2000,4000'); ap.add_argument('--out', required=True)
    a = ap.parse_args()
    torch.set_num_threads(1); torch.manual_seed(a.seed)
    els, mul = (alt_group(5) if a.group == 'A5' else sym_group(4))
    n = len(els)
    train, test, cls, f = split(mul, a.frac, a.seed, 1)
    _, _, cls_all, _ = split(mul, a.frac, a.seed, 1, ALL_I)
    tr = sorted(train); Xtr = torch.tensor(tr); Ytr = torch.tensor([f(x) for x in tr])
    Xte = torch.tensor(test); Yte = torch.tensor([f(x) for x in test])
    cl = [cls[x] for x in test]; cla = [cls_all[x] for x in test]
    model = TF(n) if a.arch == 'tf' else GRUm(n)
    opt = torch.optim.AdamW(model.parameters(), lr=a.lr, weight_decay=a.wd)
    evs = set(int(s) for s in a.evalsteps.split(','))
    g = torch.Generator().manual_seed(a.seed)
    res = dict(group=a.group, frac=a.frac, seed=a.seed, arch=a.arch, n_train=len(tr), n_test=len(test),
               nparams=sum(p.numel() for p in model.parameters()), evals={})
    t0 = time.time()
    for step in range(1, a.steps + 1):
        idx = torch.randint(0, len(tr), (a.bs,), generator=g)
        loss = F.cross_entropy(model(Xtr[idx]), Ytr[idx])
        opt.zero_grad(); loss.backward(); opt.step()
        if step in evs:
            model.eval()
            with torch.no_grad():
                trc = (model(Xtr).argmax(-1) == Ytr).float().mean().item()
                pred = torch.cat([model(Xte[i:i + 8192]).argmax(-1) for i in range(0, len(Xte), 8192)])
                corr = (pred == Yte).tolist()
            acc = {}
            for name, labels in (('restricted', cl), ('allI', cla)):
                for c in 'LPU':
                    v = [corr[i] for i in range(len(corr)) if labels[i] == c]
                    acc[f'{name}_{c}'] = (sum(v) / len(v), len(v)) if v else (None, 0)
            res['evals'][step] = dict(train_acc=trc, train_loss=float(loss.detach()), test_acc=sum(corr) / len(corr), acc=acc,
                                      secs=round(time.time() - t0, 1))
            model.train()
    with open(a.out, 'a') as fh: fh.write(json.dumps(res) + '\n')
    print(json.dumps(res['evals'][max(evs)]))


if __name__ == '__main__':
    main()
