// Exploratory enumeration, floating point. No proof relies on this program.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using V=array<int,5>;
using M=array<V,5>;
struct Arm {V weight; int d;};
vector<Arm> arms(int n,int active) {
 vector<Arm> out;
 auto rec=[&](auto&& self,int start,int left,int d,V W)->void{
  if(!left) {
   if(active<0||d==active)out.push_back({W,d});
   return;
  }
  for(int i=start;i<32;++i) {
   int k=__builtin_popcount(i);
   if(k!=1&&k!=2)continue;
   V a=W;
   for(int x=0;x<5;++x)a[x]*=k-((i>>x)&1);
   self(self,i,left-1,d+(k==2),a);
  }
 };
 rec(rec,0,n,0,{1,1,1,1,1});return out;
}
vector<M> diagonal(int active){
 vector<M> out;
 for(int i=0;i<32;++i) {
  if(active?__builtin_popcount(i)!=3:i!=0)continue;
  M z;
  for(int x=0;x<5;x++)for(int y=0;y<5;y++)z[x][y]=active?__builtin_popcount(i&~(1<<x)&~(1<<y)):1;
  out.push_back(z);
 }
 return out;
}
struct Wing {M weight;int d;};
vector<Wing> wing(int e,int d){
 vector<Wing> out;
 for(auto a:arms(3-e,d-e))for(auto m:diagonal(e)){
  for(int x=0;x<5;x++)for(int y=0;y<5;y++)m[y][x]*=a.weight[x];
  out.push_back({m,a.d+e});
 }
 return out;
}
using Vec=array<double,9>;
int main(int argc,char**argv) {
 if(argc<7)return 2;
 int e=atoi(argv[1]),f=atoi(argv[2]),d=atoi(argv[3]),h=atoi(argv[4]),l=atoi(argv[5]);
 double u=atof(argv[6]);
 int miss=argc>7?atoi(argv[7]):0;
 int freq=argc>8?atoi(argv[8]):1;
 int k=argc>9?atoi(argv[9]):3;
 int dummy=(miss&2)?1:4;
 if(k<3&&!(miss>>dummy&1))abort();
 auto A=wing(e,d),C=wing(f,l);
 auto B=arms(3-e-f,h-e-f);
 if(k<=2){
   M w{}; for(auto &row:w) row[dummy]=1;
   C={{w,0}};
 }
 if(k==1){V w{};w[dummy]=1;B={{w,0}};}
 if(k<3)l=-2;
 long long n=0;
 double worst=0;Vec ext{};
 for(int i=0;i<(int)A.size();++i)for(int j=(e==f&&d==l?i:0);j<(int)C.size();++j)for(auto b:B){
  static unsigned seed=1298759543;
  seed=seed*1664525u+1013904223u;
  if((seed>>8)%freq)continue;
  const auto& a=A[i];const auto& c=C[j];
  int dg[]={a.d,b.d+e+f,c.d};
  // avoiding one color on each wing, conditional on the middle child
  int left[5][5],right[5][5];
  for(int y=0;y<5;y++) {
   int s=0,t=0;
   for(int x=0;x<5;x++){s+=a.weight[y][x];t+=c.weight[y][x];}
   for(int x=0;x<5;x++){left[x][y]=s-a.weight[y][x];right[x][y]=t-c.weight[y][x];}
  }
  auto Z=[&](int x,int y,int z){
   int s=0;
   for(int k=0;k<5;k++)if(k!=y)s+=left[x][k]*b.weight[k]*right[z][k];
   return s;
  };
  int p[5],sum=0;
  for(int x=0;x<5;x++){p[x]=(miss>>x&1)?0:Z(x,x,x);sum+=p[x];}
  if(p[2]<p[3]||p[3]<p[4])continue;
  ++n;
  Vec out;
  for(int x=0;x<5;x++)out[x]=p[x]/double(sum);
  for(int v=1;v<5;v++){
   if((miss>>v)&1){out[4+v]=0;continue;}
   int z[8];
   for(int r=0;r<8;r++)z[r]=Z((r&1)?0:v,(r&2)?0:v,(r&4)?0:v);
   double s=0;
   for(int r=0;r<7;r++){
    for(int t=0;t<3;t++)if(!(r&(1<<t))){
     int m=0;
     for(int k=0;k<5;k++){
      if(t==1?(k==0||k==v):(k==((r&2)?0:v)))continue;
      int x=(r&1)?0:v,y=(r&4)?0:v;
      m+=(left[x][k]-(t==0?a.weight[k][0]:0))*b.weight[k]*
         (right[y][k]-(t==2?c.weight[k][0]:0));
     }
     int den=max(z[r],z[r|(1<<t)]);
     double cost=u==0?1.-double(m)/den:1.-2*u*sqrt(double(m)/sum)+u*u*den/sum;
     s+=dg[t]*cost*(__builtin_popcount(r)==1?1:2);
    }
   }
   out[4+v]=s/6;
  }
  if(out[0]>=out[1]){
   double q=out[1]/(1-out[0])*out[5];
   for(int k=2;k<5;k++)q+=out[k]*out[4+k]*(out[0]-out[1])/(1-out[0])/(1-out[1]);
   if(q>worst){worst=q;ext=out;}
  }
  fwrite(out.data(),sizeof(double),9,stdout);
 }
 fprintf(stderr,"n %lld, max %.9f ",n,worst);for(auto v:ext)fprintf(stderr,"%.6f ",v);fprintf(stderr,"\n");
}
