"""Deterministic ordered parallel batches for the largest input signature."""
import argparse
import concurrent.futures
import csv
import gzip
import json
import sys
import tempfile
from collections import Counter
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from transport import run

def batch(inp):
    head,start,rows,k,max_n,pad=inp
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)/'part.gz'
        with gzip.open(p,'wt',encoding='utf-8',newline='') as f:
            w=csv.writer(f);w.writerow(head);w.writerows(rows)
        out=[]
        class Sink:
            def writerow(self,row):
                row[0]+=start
                out.append(row)
        count=run(p,Sink(),k,max_n,pad)
    return out,count

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('--output',required=True)
    p.add_argument('--jobs',type=int,default=6)
    p.add_argument('--max-n',type=int,default=2)
    p.add_argument('--padding',type=int,default=7)
    a=p.parse_args()
    with gzip.open(a.source,'rt',encoding='utf-8',newline='') as raw:
        rd=csv.reader(raw); h=next(rd); data=list(rd)
    k=int(a.source.name[0])
    tasks=[(h,start,data[start:start+48],k,a.max_n,a.padding)
           for start in range(0,len(data),48)]
    total=Counter()
    with open(a.output,'w',encoding='utf-8',newline='') as dst:
        w=csv.writer(dst);w.writerow(['source',a.source.name])
        w.writerow(['row','states','result','requested_n','trials','successful_code_or_first_failure'])
        with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as exc:
            for idx,(rows,ct) in enumerate(exc.map(batch,tasks)):
                w.writerows(rows)
                dst.flush()
                total.update(ct)
                if idx%10==0:
                    print('last complete row',min(48*(idx+1),len(data)),dict(total),flush=True)
    print(a.source.name,dict(sorted(total.items())),flush=True)
