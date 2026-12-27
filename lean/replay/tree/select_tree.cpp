// Integral certificate for large heads. Only integer tests can close a box.
// Build with clang++ -O3 -std=c++17. See Select.md for arithmetic bounds.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
using namespace std;
using I=int64_t;
using W=__int128_t;
constexpr int A=100000, M=5*A, S=1000000000;
#ifdef SELECT_ASSUME
constexpr int J=320;
#else
constexpr int J=150;
#endif
#ifdef SELECT_LONG
constexpr int N=96;
#else
constexpr int N=40;
#endif
constexpr I A2=I(A)*A, P=1000000000000000LL;
constexpr I target=797887000; // F >= .797885 after the minorant error
inline I square(I x){return x*x;}
inline I up(I a,I b){return (a*b+S-1)/S;}
inline I dn(I a,I b){return a*b/S;}
inline I pos(I a){return max<I>(0,a);}
inline I caproot(I a){I v=sqrt(double(a));while(square(v)<a)++v;while(v>0&&square(v-1)>=a)--v;return v;}
int cs[M/2+1],expL[10000],expH[60001];
inline int coslo(int i){return max(0,cs[i]-1);}
inline int coshi(int i){return min(S,cs[i]+2);}
inline int phi(int q){int i=q%(2*M);if(i>M)i=2*M-i;return i>M/2?-coshi(M-i):coslo(i);}
inline int expon(I x){ // argument x*10^-8 times pi²/2
    if(x>=600000000)return 1;
    return up(expL[x%10000],expH[x/10000]);
}
inline I nth(I a,I n){
    I r=S;
    while(n){if(n&1)r=dn(r,a);a=dn(a,a);n>>=1;}
    return r;
}
using V=array<I,J+1>;
vector<V> rows;
int freq;
#ifdef SELECT_ASSUME
#include "select_assume.h"
#ifdef SELECT_CATALOG
#include "select_catalog.h"
#endif
#endif
struct Limit{int i,j,d,c;};
vector<Limit> limits,threes;
struct Near{I floor,coarse;vector<Limit> choices;};
Near bands[J+1];
#ifdef SELECT_LONG
// k=(4^f,3^(g-f),2^(i-g),1^(j-i)), through a single four or two threes.
struct LongLimit{int f,g,i,j,c;};
vector<LongLimit> longer;
void long_caps(){
    for(int j=1;j<=N;j++)for(int i=0;i<=j;i++)
    for(int g=0;g<=min(i,2);g++)for(int f=0;f<=min(g,2-g);f++){
        int d=j+3*i+5*g+7*f, e=12*i+60*g+168*f;
        if(d%2)continue;
#ifdef SELECT_ASSUME
        int top=1+(i>0)+(g>0)+(f>0);
        int more=top<=assumedTop && 10*e<=(assumedRatio-10)*d?assumedRadius[tier(e,d)]:0;
        if(f==1 && g==1 && i<=11)more=max(more,starRadius(e,d));
#ifdef SELECT_CATALOG
        if(d<=160 && g>0)more=max(more,exactRadius[0][f][g-f][i-g][d/2]);
#endif
#else
        int more=0;
#endif
        bool previous=5*e<=16*d || (j-i+g-f==2 && 2*e<=7*d) || (g==2 && f==0 && i==j);
        if(!previous && !more)continue;
        int r=i==0?714:(d>=16*square(1+(i>0)+(g>0)+(f>0)) && 5*e<=16*d?700:600);
        r=max(more,previous?r:0);
        int b=int(d*A/sqrt(d+square(r)*1.e-6));
        while(W(b)*b*(1000000*d+square(r))<W(A2)*d*d*1000000)++b;
        longer.push_back({f,g,i,j,b});
    }
}
#endif
#ifdef SELECT_CELL
I roots[1025],caps[1025][3];
void cell_init(){
    for(int d=1;d<=1024;d++){
        roots[d]=caproot(d*A2);
        int r[3]={600,700,714};
        for(int i=0;i<3;i++){
            I c=I(d*A/sqrt(d+square(r[i])*1.e-6));
            while(W(c)*c*(1000000*d+square(r[i]))<W(A2)*d*d*1000000)++c;
            caps[d][i]=c;
        }
    }
}
#endif
void prepare(){
#ifdef SELECT_ASSUME
    assume_init();
#ifdef SELECT_CATALOG
    catalog_init();
#endif
#endif
#ifdef SELECT_CELL
    cell_init();
#endif
    for(int i=0;i<=M/2;i++){
        I x=I(3141592653589793LL*W(i)/M);
        I term=P,sum=P;
        for(int k=1;k<=12;k++){
            term=I((W(term)*x/P)*x/(P*(2*k)*(2*k-1)));
            sum+=k&1?-term:term;
        }
        cs[i]=int(max<I>(0,sum)/1000000);
    }
    I z=P;for(int i=0;i<10000;i++){
        expL[i]=(z+999999)/1000000;
        z=I((W(z)*(P-49348020)+P-1)/P);
    }
    I mult=z;z=P;
    for(auto& y:expH){y=(z+999999)/1000000;z=I((W(z)*mult+P-1)/P);}
    for(int n:{25,31,41,51,61,81,101,121,151,181,201,241,281,301,321}){
        if(n>freq+1)break;
        V row={};I sum=0,der=0;
        for(int j=1;j<n;j++){
            double a=M_PI*j/n,s=j%2?-1.:1.;
            row[j]=floor(S*10.*(1-j/double(n)-s*sin(a)/M_PI)/(n*n*(1+s*cos(a))));
            assert(row[j]>=0);sum+=row[j];der+=row[j]*j*j;
        }
        assert(2*sum<=5LL*S);
        // Grid 1/5000 on [0,5], chord error <= 2/5 sum j²w_j / (8*5000²).
        I high=0;
        for(int i=0;i<=25000;i++){
            I val=-I(i)*(I(S)*S/5000);
            for(int j=1;j<n;j++)val+=row[j]*(S-phi(i*j*20));
            high=max(high,val);
        }
        assert(high+der*2<=I(2000)*S);
        rows.push_back(row);
    }
    for(int i=0;i<=N;i++)for(int j=i;j<=N;j++){
        int d=3*i+j; // k=(2^i,1^(j-i))
        if(!d||d%2)continue;
        int r=i?600:714;
#ifdef SELECT_ASSUME
        if(1+(i>0)<=assumedTop)r=max(r,assumedRadius[tier(12*i,d)]);
#endif
        int b=int(d*A/sqrt(d+square(r)*1.e-6));
        while(W(b)*b*(1000000*d+square(r))<W(A2)*d*d*1000000)++b;
        limits.push_back({i,j,d,b});
    }
    // Single three, i-1 twos, j-i ones.
    for(int i=1;i<=N;i++)for(int j=i;j<=N;j++){
        int d=5+3*i+j;
        if(d%2 || 5*(72+12*(i-1))>16*d)continue;
        int b=int(d*A/sqrt(d+.36));
        while(W(b)*b*(100*d+36)<W(A2)*d*d*100)++b;
        threes.push_back({i,j,d,b});
    }
    for(int j=1;j<=freq;j++){
        auto& w=bands[j];w.floor=w.coarse=4*A2;
        // For d>40 and all higher shells it suffices to use rho=.6.
        for(int d=2;d<=int(square(j+10)/25+4);d+=2){
            I b=I(d*A/sqrt(d+.36));
            while(W(b)*b*(100*d+36)<W(A2)*d*d*100)++b;
            I val=square(j*A/5)+A2*d-2*(j*A/5)*b;
            if(d>40)w.floor=min(w.floor,val);
            w.coarse=min(w.coarse,val);
        }
        for(auto e:limits)if(e.d<=40){
            I cost=square(j*A/5)+A2*e.d-2LL*(j*A/5)*e.c;
            if(cost<w.floor)w.choices.push_back(e);
        }
    }
}
struct Box{
    int n=0,t=0;
    array<int,N> lo={},hi={};
};
#ifdef SELECT_CELL
// In one known cell control the deviation of the score from sqrt(d).
I in_cell(const Box& a,int j,I val){
    int d=0,E=0,odds=0,g=0;
    I cost=0;
    for(int i=0;i<a.n;i++){
        int x=j*a.lo[i],y=j*a.hi[i],k=(x+M/2)/M;
        d+=k*k; E+=k*k*(k*k-1); odds+=k&1;
        g|=k; cost+=square(max(0,max(k*M-y,x-k*M)));
    }
    if(d==0 || d>1024)return val;
    int top=(j*a.hi[0]+M/2)/M;
    I L=roots[d],z=j*A/5;
    I off=0;
    for(int i=0;i<a.n;i++){
        I k=(j*a.lo[i]+M/2)/M;
        I dx=max<I>(0,max(k*A-(L*a.hi[i]+A-1)/A,(L-1)*a.lo[i]/A-k*A));
        off+=square(dx);
    }
    I gap=square(max<I>(0,max(z-L,L-1-z)))+I(W(z)*off/L);
    if(5*E<=16*d || (odds==2 && 2*E<=7*d)){
        int r=top==1?2:(d>=16*top*top && 5*E<=16*d);
        gap=max(gap,square(z)+d*A2-2*z*caps[d][r]);
    }
#ifdef SELECT_ASSUME
    if(top<=assumedTop && 10*E<=(assumedRatio-10)*d)
        gap=max(gap,square(z)+d*A2-2*z*conditionalCap[tier(E,d)][d]);
#endif
    if(g%2==0 && d%8==0){
        // Only the first halving is used.
        int u=d/4,v=(E+d)/16-u;
#ifdef SELECT_ASSUME
        if(top/2<=assumedTop && 10*v<=(assumedRatio-10)*u)
            gap=max(gap,square(z)+d*A2-4*z*conditionalCap[tier(v,u)][u]);
#endif
        if(5*v<=16*u){
            int r=top==2?2:(u>=4*top*top);
            gap=max(gap,square(z)+d*A2-4*z*caps[u][r]);
        }
    }
    return up(val,expon(pos(gap-(cost+24)/25)/100));
}
#endif
#ifdef SELECT_PROFILE
V profileRaw,profileCell,profileDiff;
I profileScore;
int profileRow,profileTail;
#endif
#ifdef SELECT_ASSUME
#include "select_assume.inc"
#ifdef SELECT_CATALOG
#include "select_catalog.inc"
#endif
#endif
I checks=0;
I bound(const Box& a){
    checks++;
    I l=0,h=0;
    int p[N+1]={},q[N+1]={};
    for(int i=0;i<a.n;i++){
        if(a.lo[i]>a.hi[i])return target;
        l+=square(a.lo[i]);h+=square(a.hi[i]);
        p[i+1]=p[i]+a.lo[i];q[i+1]=q[i]+a.hi[i];
    }
    if(l>A2)return target;
#ifdef SELECT_PAIR
    if(a.hi[0]+(a.n>1?a.hi[1]:a.t)<=40000)return target;
#ifdef SELECT_FOUR
    if(a.hi[0]<=31000 && a.hi[0]+(a.n>1?a.hi[1]:a.t)<=46000 &&
       q[min(a.n,4)]+max(4-a.n,0)*a.t<=80000)return target;
#endif
#endif
#ifdef SELECT_GROUP
    // Select §14. The smaller sign need not have been exposed.
    for(int m=1;m<=2 && m+4<=a.n;m++){
        I rest=A2-square(a.lo[0])-(m==2?square(a.lo[1]):0);
        for(int j=m+4;j<=a.n;j++){
            int n=j-m;
            I group=p[j]-p[m], small=j<a.n?a.lo[j]:0;
            if(m==2 && n*a.hi[0]>16*group)continue;
            if(25*(rest-square(small))*n*n<=(25*n+4)*square(group))return target;
        }
    }
#endif
#ifdef SELECT_LONG
    for(auto v:longer){
        if(v.j>a.n)break;
        if(p[v.f]+p[v.g]+p[v.i]+p[v.j]>=v.c)return target;
    }
#else
    for(auto v:limits)if(v.j<=a.n&&p[v.i]+p[v.j]>=v.c)return target;
    for(auto v:threes)if(v.j<=a.n&&p[1]+p[v.i]+p[v.j]>=v.c)return target;
#endif
    int t=min<I>(a.t,caproot(A2-l));
    for(int i=a.n;i<40;i++)q[i+1]=q[i]+t;
    I lo=A2-l,hi=pos(A2-h);
#ifdef SELECT_SLACK
    // A chord for x² on each exposed interval, with one score constraint.
    if(a.n>=3){
        for(const auto& b:longer){
            if(b.j>a.n)break;
            if(b.j+5<a.n)continue;
            int gap=q[b.f]+q[b.g]+q[b.i]+q[b.j]-b.c;
            if(gap<=0)continue;
            int d=b.j+3*b.i+5*b.g+7*b.f;
            I mult=2*b.c/d;
            I gain=gap*mult;
            if(gain<=hi+h-A2)continue;
            for(int i=0;i<b.j && gain>0;i++){
                I m=1+(i<b.i)+(i<b.g)+(i<b.f);
                gain-=(a.hi[i]-a.lo[i])*pos(m*mult-a.hi[i]-a.lo[i]);
            }
            hi=max(hi,A2-h+gain);
        }
        if(hi>lo)return target;
    }
#endif
#ifdef SELECT_PROFILE
    profileRaw={};profileCell={};profileTail=t;
#endif
#ifdef SELECT_ASSUME
    // §6. Only a hypothetical cost count, not a replay certificate.
    if(a.hi[0]<=35000 && hi>=square(a.hi[0]) && t<=7000){
        I beta=0;
        for(int i=0;i<a.n;i++)beta+=square(square(a.lo[i]));
        if(25*square(t)*A2<=beta)return target;
    }
#endif
    V w={};
    for(int j=1;j<=freq;j++){
        I val=S;
        if(j*a.hi[0]<=M/2){
            for(int i=0;i<a.n;i++)val=up(val,coshi(j*a.lo[i]));
            val=up(val,expon(j*j*lo/2500));
        }else{
            int z=j*A/5;
            int tail=j*t;
            bool signedok=tail<M/2,odd=false;
            I low=S;
#ifdef SELECT_TRANSFER
            I residual=A2-h;
#endif
            for(int i=0;i<a.n;i++){
                int x=j*a.lo[i],y=j*a.hi[i],v=x/M;
                int d=max(0,min(x-v*M,(v+1)*M-y));
                val=up(val,coshi(d));
#ifdef SELECT_TRANSFER
                if(y<=M/2)residual+=square(a.hi[i])-square(a.lo[i]);
#endif
                if(signedok){
                    int u=(x+M/2)/M;
                    if(u!=(y+M/2)/M)signedok=false;
                    else{
                        odd^=u%2;
                        I vmin=coslo(max(abs(x-u*M),abs(y-u*M)));
#ifdef SELECT_TRANSFER
                        if(t>0 && abs(y-u*M)>abs(x-u*M)){
                            I den=expon((square(y)-square(x))/2500);
                            vmin=min<I>(coslo(abs(x-u*M)),vmin*S/den);
                        }
#endif
                        low=dn(low,vmin);
                    }
                }
            }
            if(signedok&&odd){
                if(t>0){
                    I pow=lo/square(t),last=caproot(lo%square(t));
                    low=dn(low,dn(nth(coslo(tail),pow),coslo(j*last)));
                }
                val=-low;
            }else{
#ifdef SELECT_CELL
                I cell=signedok && val>100000?in_cell(a,j,val):val;
#endif
#ifdef SELECT_TRANSFER
                if(tail<=M/2)val=up(val,expon(j*j*max(hi,residual)/2500));
#else
                if(tail<=M/2)val=up(val,expon(j*j*hi/2500));
#endif
                else if(tail<M){
                    // z_eff=(M-j*t)/(5*t).
                    I e=I(W(square(M-tail))*hi/(2500*square(t)));
                    val=up(val,expon(e));
                }
#ifdef SELECT_CELL
#ifdef SELECT_PROFILE
                profileRaw[j]=val;
#endif
                val=min(val,cell);
#ifdef SELECT_PROFILE
                profileCell[j]=val;
#endif
#endif
                if(j*a.hi[0]<5*M/2||tail<3*M/2){
                    I d=bands[j].floor;
                    if(j*a.lo[0]<=M/2)d=min(d,square(z));
                    for(auto e:bands[j].choices){
                        int score=min(e.c,q[e.i]+q[e.j]);
                        d=min(d,square(z)+e.d*A2-2LL*z*score);
                    }
                    if(j*a.hi[0]>=5*M/2){
                        I excess=0;
                        for(int i=0;i<a.n;i++){
                            int b=(j*a.hi[i]+M/2)/M;
                            if(b<2)break;
                            excess+=square(b)*(square(b)-1);
                        }
                        // If ratio>4.2, d < 5 excess/16.
#ifdef SELECT_NORM
                        // R>4.2 requires d even and 16*d < 5*excess.
                        I last=2*((5*excess-1)/32);
                        I lower=square(pos(z-caproot(last*A2)));
                        int b=(j*a.hi[0]+M/2)/M;
                        if((j*a.lo[0]+M/2)/M==b){
                            I rem=pos(last-square(b));
                            I s=pos(caproot(A2-square(a.hi[0]))-1);
                            I first=max<I>(0,max(j*a.lo[0]-b*M,b*M-j*a.hi[0]))/5;
                            lower=max(lower,square(first)+square(pos(j*s/5-caproot(rem*A2))));
                        }
                        d=min(d,lower);
#else
                        d=min(d,square(pos(z-caproot((5*excess*A2+15)/16))));
#endif
                        // A coefficient >2 is not listed among d<=40.
                        d=min(d,bands[j].coarse);
                    }
                    val=min<I>(val,expon(pos(d)/100));
                }
#ifdef SELECT_ASSUME
                val=hypothetical(a,j,t,val);
                if(stars)val=star_bound(a,j,t,val);
#ifdef SELECT_CATALOG
                val=finite_shell(a,j,t,val,q);
#endif
#endif
            }
        }
        w[j]=S-val;
    }
    I best=0;
    for(const auto& row:rows){
        I sum=0;
        for(int j=1;j<=freq;j++)sum+=w[j]*row[j];
#ifdef SELECT_PROFILE
        if(sum>best)profileRow=&row-&rows[0];
#endif
        if(sum>best)best=sum;
    }
#ifdef SELECT_PROFILE
    profileDiff=w;profileScore=best;
#endif
    return min(target,best/S);
}
I budget,nodes=0,miss=0;
int deepest=0,length=0;
void solve(const Box& a,I cur,int depth){
    nodes++;
    deepest=max(deepest,depth);length=max(length,a.n);
    if(cur>=target)return;
    if(depth>=160||a.n>=N||nodes>budget){
        if(miss<2){
            printf("open depth %d %.8g t%d ",depth,cur*1.e-9,a.t);
            for(int i=0;i<a.n;i++)printf("%d-%d ",a.lo[i],a.hi[i]);puts("");
        }
        miss++;return;
    }
    double best=-1e100;
    I vl=0,vr=0;Box left,right;
    for(int i=-1;i<a.n;i++){
        int x=i<0?0:a.lo[i],y=i<0?a.t:a.hi[i];
        if(x+1>=y)continue;
        for(int s:{4,6,8}){
            int cut=x+((y-x)*(s+(i<0))+5)/10;
            if(cut<=x||cut>=y)continue;
            Box b=a,d=a;
            if(i<0){b.t=cut;d.lo[d.n]=cut;d.hi[d.n++]=a.t;for(int k=0;k<a.n;k++)d.lo[k]=max(d.lo[k],cut);}
            else{
                for(int k=i;k<a.n;k++)b.hi[k]=min(b.hi[k],cut);
                b.t=min(b.t,cut);
                for(int k=0;k<=i;k++)d.lo[k]=max(d.lo[k],cut);
            }
            I f=bound(b),g=bound(d);
            double gain=double(f+g+2*min(f,g)-4*cur)/(target-cur);
            double score=sqrt(double(y)*(y-x)*(i<0?.15:1.))*(.1+gain);
            if(score>best){best=score;left=b;right=d;vl=f;vr=g;}
        }
    }
    if(best<-1.e90){miss++;return;}
    solve(left,vl,depth+1);
    solve(right,vr,depth+1);
}
int main(int argc,char**argv){
    if(argc!=5){puts("lo hi frequencies budget");return 2;}
    Box a;a.n=1;a.lo[0]=atoi(argv[1]);a.hi[0]=a.t=atoi(argv[2]);
    freq=atoi(argv[3]);budget=atoll(argv[4]);
    assert(0<a.lo[0]&&a.lo[0]<=a.hi[0]&&a.hi[0]<=80000&&freq<=J&&freq>=24);
    prepare();
    solve(a,bound(a),0);
    printf("[%d,%d] J%d nodes %lld checks %lld depth %d length %d open %lld\n",a.lo[0],a.hi[0],freq,nodes,checks,deepest,length,miss);
    return miss!=0;
}
