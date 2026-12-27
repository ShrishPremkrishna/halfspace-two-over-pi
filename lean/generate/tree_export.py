"""Produce the untrusted certificate search from the pinned pilot.

python3 generate/tree_export.py .out/trees
Within that directory, run separately:
  clang++ -O3 -std=c++17 export.cpp -o export
  ./export 33000 55000 60 300000 <caps700 >tree60
  TAIL=.15 EXPO=.5 ./export 55000 60000 100 50000 <caps700 >treeMiddle
  TAIL=.15 EXPO=.5 ./export 60000 80000 100 50000 <caps700 >treeHigh

The tree is in preorder. D = energy/consistency, B = block, C = cut,
T = row index and modes. The arithmetic here only proposes a proof.
"""
from pathlib import Path
from subprocess import run
from sys import argv, executable

out = Path(argv[1])
run([executable,'generate/sel_tree_pilot.py',str(out)],check=True)
s = (out/'tree.cpp').read_text()

def change(old,new):
    global s
    assert old in s, old
    s=s.replace(old,new)

# Use the exact upper score rounding and the same shells as TreeBand.
# Leave one extra millionth for the different cosine and exponential enclosures.
change('797887000','797888000')
change(')<W(A2)*d*d',')<=W(A2)*d*d')
change('d<=int(square(j+10)/25+4)','d<=484')
change('int t=min<I>(a.t,caproot(A2-l));','int t=a.t;')
change('int minB;', '''int minB;
double tailWeight,expo;
bool record=false;
char method[J+1];''')
change('minB=getenv("BMIN")?atoi(getenv("BMIN")):0;', '''minB=a.lo[0]<55000?33000:0;
    tailWeight=getenv("TAIL")?atof(getenv("TAIL")):.65;
    expo=getenv("EXPO")?atof(getenv("EXPO")):.25;''')
change('sqrt(double(y)*(y-x)*(i<0?.15:1.))','pow(double(y)*(y-x)*(i<0?tailWeight:1.),expo)')
change('for(auto v:threes)if(v.j<=a.n&&p[1]+p[v.i]+p[v.j]>=v.c)return target;', '')
change('for(auto v:limits)if(v.j<=a.n&&p[v.i]+p[v.j]>=v.c)return target;',
    '''for(auto v:limits)if(v.j<=a.n&&p[v.i]+p[v.j]>=v.c){
        if(record)printf("B %d %d\\n",v.i,v.j-v.i);
        return target;
    }''')
for test in ['a.lo[i]>a.hi[i]','l>A2','s<W(minB)*minB*A2']:
    change(f'if({test})return target;',f'if({test}){{if(record)puts("D");return target;}}')
change('        I val=S;', '''        I val=S;
        if(record)method[j]='0';''')
# Nonpositive products contribute at least one unit of loss.
start=s.index('            if(signedok&&odd){')
end=s.index('            }else{\n#ifdef SELECT_CELL',start)
s=s[:start]+'''            if(signedok&&odd){
                if(record)method[j]='2';
                val=0;
'''+s[end:]
start=s.index('#ifdef SELECT_NORM')
end=s.index('#endif',start)+len('#endif')
s=s[:start]+"""                        I last=2*((excess-1)/14);
                        I root=I(sqrt(double(last*A2)))+1;
                        while(square(root)<=last*A2)++root;
                        d=min(d,square(pos(z-root)));"""+s[end:]
change('val=min<I>(val,expon(pos(d)/100));','''I shell=expon(pos(d)/100);
                    if(record && shell<val)method[j]='1';
                    val=min(val,shell);''')
change('if(sum>best)best=sum;', '''if(record && sum>=target*S){
            printf("T %d ",int(&row-&rows[0]));
            // Omit the least useful terms first, stopping at the replay margin.
            vector<int> order;
            for(int j=1;j<=freq;j++)if(row[j])order.push_back(j);
            sort(order.begin(),order.end(),[&](int i,int j){
                return make_pair(w[i]*row[i],i)<make_pair(w[j]*row[j],j);
            });
            for(auto j:order){
                if(sum-w[j]*row[j]<target*S)break;
                sum-=w[j]*row[j];method[j]='3';
            }
            for(int j=1;j<=freq;j++)if(row[j])putchar(method[j]);
            puts("");
            return target;
        }
        if(sum>best)best=sum;''')
change('    if(cur>=target)return;', '''    if(cur>=target){record=true;I got=bound(a);assert(got>=target);record=false;return;}
    if(miss)return;''')
change('    double best=-1e100;','    int axis,threshold;double best=-1e100;')
change('best=score;left=b;','axis=i+1;threshold=cut;best=score;left=b;')
change('    solve(left,vl,depth+1);','''    printf("C %d %d\\n",axis,threshold);
    solve(left,vl,depth+1);''')
change('    solve(a,bound(a),0);','''    for(auto row:rows){printf("R");for(int j=1;j<=freq;j++)if(row[j])printf(" %lld",row[j]);puts("");}
    solve(a,bound(a),0);''')
change('    printf("[%d,%d] J','    fprintf(stderr,"[%d,%d] J')
change('freq<=J','freq<=100')
(out/'export.cpp').write_text(s)
