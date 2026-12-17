"""Make deterministic Lean proof batches from the pinned JSONL corpus."""
from pathlib import Path
from collections import defaultdict
from export_lower import rows
import sys

def pack(r):
    i,p,q,l,h,u = r
    assert i<19683 and p<8 and q<8 and max(l,h,u)<16384
    return i + 32768*(p+8*(q+8*(l+16384*(h+16384*u))))

def generate(corpus, target, start=0, stop=77):
    grouped = defaultdict(list)
    for row in rows(corpus):
        grouped[row[0]//256].append(row)
    target.mkdir(parents=True,exist_ok=True)
    for g in range(start,stop,4):
        end=min(stop,g+4)
        content = ["import P10.ThreeLower", "", "set_option maxRecDepth 10000", "set_option maxHeartbeats 0", "", "namespace P10.ThreeLower", ""]
        for j in range(g,end):
            group=grouped[j]
            assert group
            aa=sum(r[1]==7 for r in group)
            content += [
                f"def batch{j} : Batch where",
                f"  lo := {j*256}",
                f"  hi := {min(19683,(j+1)*256)}",
                f"  absolute := {aa}",
                f"  relative := {len(group)-aa}",
                "  rows := [",
            ]
            data=[str(pack(r)) for r in group]
            content.extend("    "+", ".join(data[k:k+8])+("," if k+8<len(data) else "") for k in range(0,len(data),8))
            content += ["  ]", "  checked := by decide +kernel", ""]
        content += ["end P10.ThreeLower", ""]
        (target/f"Rows{g:02}.lean").write_text('\n'.join(content))

if __name__ == '__main__':
    generate(Path(sys.argv[1]),Path(sys.argv[2]),*map(int,sys.argv[3:]))
