"""Reproduce the .70 tree size experiments. This is an untrusted search.
Run python3 generate/sel_tree_pilot.py SCRATCH from the library. In SCRATCH,
run the build and each count individually:
  clang++ -O3 -std=c++17 -DSELECT_NORM tree.cpp -o tree
  BMIN=0 ./tree 60000 80000 100 60000 <caps700
  BMIN=0 ./tree 55000 60000 100 80000 <caps700
  BMIN=28000 ./tree 28000 55000 100 1200000 <caps700
No other compile-time switches are supported in this pilot.
"""
from pathlib import Path
from sys import argv

outdir = Path(argv[1])
outdir.mkdir(exist_ok=True)
inputs = Path(__file__).resolve().parents[1] / 'replay/tree'
s=(inputs/'select_tree.cpp').read_text().replace('int freq;', '''int freq;
int cap[41][41][2];
int minB;''')
s=s.replace('int r=i?600:714;', 'int r=cap[i][j][0];assert(r);')
s=s.replace('if(d%2 || 5*(72+12*(i-1))>16*d)continue;', '''if(d%2 || (72+12*(i-1))>7*d)continue;
        int r=d>160 ? 700 : cap[i][j][1];assert(r);''')
s=s.replace('int b=int(d*A/sqrt(d+.36));\n        while(W(b)*b*(100*d+36)<W(A2)*d*d*100)++b;', '''int b=int(d*A/sqrt(d+square(r)*1.e-6));
        while(W(b)*b*(1000000*d+square(r))<W(A2)*d*d*1000000)++b;''')
s=s.replace('I b=I(d*A/sqrt(d+.36));','I b=I(d*A/sqrt(d+.49));').replace('(100*d+36)','(100*d+49)')
s=s.replace('I last=2*((5*excess-1)/32);','I last=2*((excess-1)/14);')
s=s.replace('    prepare();','''    minB=getenv("BMIN")?atoi(getenv("BMIN")):0;
    int i,j,k,r;
    while(scanf("%d%d%d%d",&i,&j,&k,&r)==4)cap[i][j][k]=r;
    prepare();''')
s=s.replace('    if(l>A2)return target;', '''    if(l>A2)return target;
    if(minB){
        W s=0;
        I rem=A2-l;
        for(int i=0;i<a.n;i++){
            I lo=square(a.lo[i]),up=square(a.hi[i]);
            I u=lo+min(up-lo,rem);
            rem-=u-lo;
            s+=W(u)*u;
        }
        s+=W(rem)*square(a.t);
        if(s<W(minB)*minB*A2)return target;
    }''')
s=s.replace("rho=.6.","rho=.7.").replace("If ratio>4.2, d < 5 excess/16.","If ratio>8, d < excess/7.")
s=s.replace("R>4.2 requires d even and 16*d < 5*excess.","R>8 requires d even and 7*d < excess.")
(outdir/'tree.cpp').write_text(s)
(outdir/'caps700').write_bytes((inputs/'caps700').read_bytes())
