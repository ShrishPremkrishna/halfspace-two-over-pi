"""Summarize evaluated boxes, including enough counts to estimate kernel time."""
import csv
import sys
from pathlib import Path
from select_middle_grid import domain

def rows(work):
    metrics = (work / 'stats').read_text().splitlines()
    observed = (work / 'validate.out').read_text().splitlines()
    final = (work / 'final.out').read_text().splitlines()
    assert len(metrics) == 177 and len(observed) == len(final) == 176
    for coords,data,result,check in zip(domain(),metrics,observed,final):
        h,H,b,B,c,n,steps,close,rect,length = map(int,data.split())
        assert coords == (h,H,b,B)
        vals = result.split()
        assert tuple(map(int,vals[:5])) == (*coords,c) and vals[8:] == ['true','true']
        N,w,low = map(int,vals[5:8])
        assert check.split() == [*map(str,coords),str(N),str(w),'true']
        yield [*coords,c,N,w,low,low-100*c,n,steps,close,rect,length]

if __name__ == '__main__':
    data = list(rows(Path(sys.argv[1])))
    assert len(data) == 176 and min(r[8] for r in data) > 0
    writer = csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
    writer.writerow('hlo hhi blo bhi threshold N step credit margin rows intervals close rectangles potentialBytes'.split())
    writer.writerows(data)
