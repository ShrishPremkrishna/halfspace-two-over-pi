// Generate the potential fields alone. No transitions, costs or labels of
// incoming edges have to be emitted. Use "all" for every box or "h0 b0".
#define SELECT_MIDDLE_BENCH
#define SELECT_MICRO
#include "select_middle.cpp"
#include <map>
#include <string>
using std::string;
using std::map;

static long long uniqueWords=0,bytes=0,words=0,lanes=0;
static string hexRow(int i,int k,int f,int last){
    auto &r=V[i];
    string result;
    for(int t=last;t>=r.start;--t){
        I x=dp[i][t][k][f];
        assert(0<=x&&x<65536);
        for(int shift=12;shift>=0;shift-=4){
            int digit=(x>>shift)&15;
            if(digit||!result.empty())result+="0123456789abcdef"[digit];
        }
    }
    return result.empty()?"0":"0x"+result;
}
static void output(int i,int last,string &s){
    auto &r=V[i];
    if(r.n)last=min(last,int(r.lam*B/(A*DU)));
    assert(last>=r.start);
    map<string,int> keys;
    string names;
    for(int k=0;k<NB;k++)for(int f=0;f<=NC;f++){
        ++words;
        auto x=hexRow(i,k,f,last);
        auto [it,added]=keys.emplace(x,int(keys.size()));
        auto name="p"+to_string(it->second);
        if(added){
            uniqueWords++;
            lanes+=last+1-r.start;
            s+="    let "+name+" : Nat := "+x+"\n";
        }
        if(!names.empty())names+=",";
        names+=name;
    }
    s+="    ⟨"+to_string(r.start)+",["+names+"]⟩";
}
int main(int argc,char**argv){
    bool all=argc==2&&string(argv[1])=="all";
    assert(all||argc==3);
    prepare();
    I x,least=Q;int count=0;
    while(scanf("%lld",&x)==1){
        h=x*1000;H=scan()*1000;b=scan()*1000;B=scan()*1000;
#ifdef SELECT_BOX
        I credit=Q;
        cnt={};
#else
        I credit=scan();
#endif
        if(!all&&(x!=atoi(argv[1])||b!=1000*atoi(argv[2])))continue;
        I score=solve();
        least=min(least,credit-score);
        string nm="box"+to_string(h/1000)+"_"+to_string(b/1000);
        string s="def "+nm+" : BoxData :=\n  ⟨"+to_string(x)+","+to_string(H/1000)+","+
            to_string(b/1000)+","+to_string(B/1000)+",[\n";
        for(int i=0;i<int(V.size());i++){
            if(i)s+=",\n";
            output(i,B<=280000?620:LAST,s);
        }
        s+="]⟩\n";
        bytes+=s.size();
        printf("%s",s.c_str());
#ifdef SELECT_BOX
        I threshold=0;
        for(int i=0;i<int(V.size());i++){
            auto &r=V[i];
            int t=r.start,k=t/10,j=t%10;
            auto &v=r.half[1];
            threshold=max(threshold,(10-j)*v[k]+(j?v[k+1]*j:0)+10*dp[i][t][0][0]);
        }
        fprintf(stderr,"%lld %lld %lld %lld %lld %zu %lld %lld %lld %zu\n",
            x,H/1000,b/1000,B/1000,threshold,V.size(),cnt.intervals,cnt.close,cnt.rect,s.size());
#else
        fprintf(stderr,"%s %zu %lld %lld %lld\n",nm.c_str(),s.size(),credit,score,credit-score);
#endif
        count++;
    }
    fprintf(stderr,"boxes %d min %lld bytes %lld words %lld unique %lld lanes %lld\n",count,least,bytes,words,uniqueWords,lanes);
    assert(count>0&&least>0);
}
