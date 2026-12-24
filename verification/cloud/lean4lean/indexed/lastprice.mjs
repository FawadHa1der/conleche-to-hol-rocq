// Finite experiments for LastTotal. Every gate and shifted price in
// the shortcut control is expressed using the level operations.
import assert from 'node:assert/strict'
const range=n=>Array.from({length:n},(_,i)=>i)
const imax=(a,b)=>b===0?0:Math.max(a,b)
const max=xs=>Math.max(0,...xs)
const toll=xs=>imax(max(xs)+xs.filter(Boolean).length+1,max(xs))
const stats={splits:0,edits:0,positivePaths:0,shared:0,controls:0}

// On a fixed support, omitting one mask and keeping all other
// candidates lowers a strict winner by one. Coordinates are in
// valuation order. The final entry is always the signal.
function check(h,k) {
  ++stats.splits
  const d=h+k,U=d+1,b=U+1,c=b+1,slots=range(U)
  const point=slots.map(i=>Number(i<h)),zero=slots.map(()=>0)
  const top=t=>[...point.slice(0,d),t]
  const full=x=>x.slice(0,h).every(Boolean)
  const live=x=>x.slice(h,d).some(Boolean)
  const band=x=>live(x)?x:x.slice(0,h)
  const label=(x,i)=>band(x).map(v=>Number(v>0)).join('')+'/'+i
  const ordinary=[]
  for (let w=1;w<2**U;++w) {
    const bits=slots.map(i=>(w>>i)&1)
    if (full(bits)||(!live(bits)&&bits[d])) continue
    const base=band(bits), t=b-base.filter(Boolean).length
    for (let i=0;i<base.length;++i) if (bits[i]) {
      const row=bits.slice()
      row[i]=t
      assert.ok(t>=2)
      ordinary.push({row,id:label(row,i)})
    }
  }
  const a=2**h-1,z=2**k-1
  assert.equal(ordinary.length,a*z+h*(a-1)*z+k*(z+1)*a+h*(2**(h-1)-1))
  stats.edits+=ordinary.length
  function input(C,id,mode='free') {
    return x=>{
      const ys=band(x),peak=max(ys),i=ys.indexOf(peak)
      const cheaper=!full(x)&&peak>0&&ys.lastIndexOf(peak)===i&&label(x,i)===id
      const ambient=Math.max(toll(ys)-Number(cheaper),full(x)?C:0)
      return Math.max(ambient,mode==='shift'?1:0,mode==='paid'&&full(x)?x[d]:0)
    }
  }

  // Run just the heavy branch on this family. Rotate the ordinary
  // questions using the first answer. On the first low hit, test
  // origin and then the potentially delayed top line.
  function run(u) {
    const qs=[],ask=x=>(qs.push(x),u(x))
    const price=ask(point)
    assert.ok(price>b)
    for(const i of range(ordinary.length)) {
      const x=ordinary[(i+price)%ordinary.length].row
      if (ask(x)<=b) return {qs,yes:ask(zero)===0&&ask(top(price+1))<=price}
    }
    return {qs,yes:false}
  }
  for(const C of [c,2*c+1,1031]) {
    const ref=input(C,null),base=run(ref)
    assert.ok(!base.yes)
    let longest=0,final
    for(const {id} of ordinary) {
      const alt=input(C,id),out=run(alt),shift=input(C,id,'shift'),paid=input(C,id,'paid')
      assert.ok(out.yes&&!run(shift).yes&&!run(paid).yes)
      ++stats.positivePaths
      const end=base.qs.findIndex(x=>alt(x)!==ref(x))+1
      assert.ok(end>0)
      assert.deepEqual(out.qs.slice(0,end),base.qs.slice(0,end))
      assert.ok(out.qs.some(x=>!ref(x)&&alt(x)!==shift(x)))
      assert.ok(out.qs.some(x=>full(x)&&x[d]<=C))
      assert.ok(out.qs.some(x=>full(x)&&x[d]>C&&alt(x)!==paid(x)))
      if(end>longest){longest=end;final=out.qs}
    }
    assert.equal(longest,ordinary.length+1)
    assert.equal(final.length,ordinary.length+3)
    for(const {id} of ordinary) {
      const alt=input(C,id)
      assert.ok(final.some(x=>alt(x)!==ref(x)))
      ++stats.shared
    }
  }
}
for(let h=1;h<=4;++h) for(let k=0;k<=3;++k)
  if(h+k>=2&&h+k<=6) check(h,k)

// Failure of a tempting replacement at h=k=1. Raise the outside
// signal winner to a shared test height and leave all other probes
// unchanged. Hidden imax floors can erase the lower-cut distinction.
const level=floor=>([m,y,t])=>Math.max(imax(7,m),
  imax(Math.max(y+3,t+2,imax(floor,t)),y))
const left=level(0),right=level(5),p=[1,0,0]
const output=([m,y,t])=>Math.max(4,imax(5,m),imax(t,m),toll([m]),imax(toll([m,y,t]),y))
const decisive=[0,1,2],low=[[0,3,0],[0,2,1],decisive,p]
const hit=(u,x,b)=>u(x)<=b&&b<output(x)
assert.equal(left(decisive),4)
assert.equal(right(decisive),5)
assert.ok(hit(left,decisive,4)&&hit(left,[0,1,3],5))
assert.ok(!low.some(x=>hit(right,x,4)))
for(let t=0;t<=512;++t) {
  for(const u of [left,right]) assert.equal(u([1,0,t]),7)
  if (t>=3) assert.equal(left([0,1,t]),right([0,1,t]))
  ++stats.controls
}
for(const x of [p,[0,0,0],[0,3,0],[0,2,1],[0,1,0],[0,0,1],[1,1,1]])
  assert.equal(left(x),right(x))
for (const u of [left,right]) {
  const witness=[1,0,20]
  assert.ok(u(witness)+5<output(witness))
}
if(process.argv.includes('--check'))
  assert.deepEqual(stats,{splits:14,edits:1299,positivePaths:3897,shared:3897,controls:513})
console.log(stats)
