// Experimental only. Compare a proposed fixed list for h >= 1, k >= 2
// with rank-by-rank maximization on each support. No Rocq data is loaded.
import assert from 'node:assert/strict'
const seq=n=>Array.from({length:n},(_,i)=>i)
const bit=i=>2**i
const weight=m=>m?1+weight(m&(m-1)):0
const zero=['const',0], num=n=>['const',n], p=i=>['param',i]
const plus=(x,n=1)=>['add',x,n], max=(x,y)=>['max',x,y], imax=(x,y)=>['imax',x,y]
const join=xs=>xs.reduce(max,zero)
const gate=(slots,t)=>slots.reduce((a,i)=>imax(a,p(i)),t)
const bump=(slots,t)=>slots.reduce((a,i)=>max(a,imax(plus(a),p(i))),t)
const price=slots=>bump(slots,join(slots.map(p)))
const reference=slots=>imax(plus(price(slots)),join(slots.map(p)))
const mask=xs=>xs.reduce((m,x,i)=>x?m|bit(i):m,0)
let seed=0x18ab0357
function roll(n) {
  seed=(Math.imul(seed,1664525)+1013904223)>>>0
  return Math.floor(n*seed/2**32)
}
function generate(width,d,depth) {
  if (!depth || roll(6)===0) return roll(4)?p(roll(width)):num(roll(d+1))
  const sub=()=>generate(width,d,depth-1)
  if (roll(4)===0) {
    const a=roll(d+1)
    return plus(generate(width,d-a,depth-1),a)
  }
  return (roll(3)?imax:max)(sub(),sub())
}

// Scalar value oracle for a level DAG, including shared subexpressions.
function compile(root,D) {
  const code=[],seen=new Map()
  function visit(z) {
    if (seen.has(z)) return seen.get(z)
    let [op,x,y]=z
    if (Array.isArray(x)) x=visit(x)
    if (Array.isArray(y)) y=visit(y)
    const i=code.push([op,x,y])-1
    seen.set(z,i)
    return i
  }
  visit(root)
  const r=[]
  function evalAt(xs) {
    for(let i=0;i<code.length;i++) {
      const [op,x,y]=code[i]
      switch(op) {
        case 'const': r[i]=x; break
        case 'param': r[i]=xs[x]; break
        case 'add': r[i]=r[x]+y; break
        case 'max': r[i]=Math.max(r[x],r[y]); break
        case 'imax': r[i]=r[y]?Math.max(r[x],r[y]):0; break
        default: assert.fail(op)
      }
    }
    return r.at(-1)
  }
  for(let i=0;i<code.length;i++) {
    const [op,x,y]=code[i]
    r[i]=op==='param'?0:op==='const'?x:op==='add'?r[x]+y:Math.max(r[x],r[y])
  }
  assert.ok(r.at(-1)<=D)
  return evalAt
}

// On one fixed support a level is the maximum of a constant and
// terms x_i + offset_i. A missing term has offset minus infinity.
// Compute this directly on the syntax, independently of the probes.
function envelope(z,bits,memo=new Map()) {
  if (memo.has(z)) return memo.get(z)
  const [op,x,y]=z
  const blank=()=>[0,...bits.map(()=>-Infinity)]
  const rec=x=>envelope(x,bits,memo)
  let r
  if (op==='param'||op==='const') {
    r=blank()
    if (op==='const') r[0]=x
    else if (bits[x]) r[x+1]=0
  } else if (op==='add') r=rec(x).map(t=>t+y)
  else {
    const b=rec(y)
    if (op==='imax'&&!b[0]&&b.slice(1).every(t=>t===-Infinity)) r=blank()
    else r=rec(x).map((t,i)=>Math.max(t,b[i]))
  }
  memo.set(z,r)
  return r
}

function experiment(h,k,D,samples) {
  const d=h+k,U=d+1,b=U+1,c=U+2,q=D+2
  assert.ok(h>=1 && k>=2 && D>=c)
  const I=seq(U),M=seq(h),Y=seq(k).map(i=>i+h)
  const markers=bit(h)-1,outside=(bit(k)-1)<<h,signal=bit(d)
  const active=m=>I.filter(i=>m&bit(i))
  const ones=m=>I.map(i=>Number(!!(m&bit(i))))
  const masks=seq(bit(U)),bits=masks.map(ones)
  const full=m=>(m&markers)===markers
  const focus=(m,i,v)=>bits[m].map((a,j)=>i===j?v:a)
  // Direct public output evaluated at the largest affordable vector
  // for each cut. Beyond D+1 every support is affordable. A missing
  // slope on a public coordinate is exactly an unbounded escape.
  function direct(z) {
    const crossing=seq(D+2).map(()=>false)
    let escape=false
    for(const m of masks) {
      const a=envelope(z,bits[m]), use=active(m)
      const priced=m&outside?use:use.filter(i=>i<h)
      const slopes=full(m)?[...priced,d]:priced
      if (slopes.some(i=>bits[m][i] && a[i+1]===-Infinity)) escape=true
      const start=Math.max(a[0],...use.map(i=>1+a[i+1]))
      for(let cut=start;cut<=D+1;cut++) {
        if (crossing[cut]) continue
        const toll=priced.length?Math.max(...priced.map(i=>cut-a[i+1]))+priced.length+1:0
        const pulse=full(m)?Math.max(c,m&signal?cut-a[d+1]:0):0
        if (Math.max(b,toll,pulse)>cut) crossing[cut]=true
      }
    }
    return escape && crossing.every(Boolean)
  }

  const rows=[],idx=new Map(),low=[],high=[],free=[],delayed=[],hard=[]
  function put(x) {
    const key=x.join(',')
    if (!idx.has(key)) { idx.set(key,rows.length);rows.push(x) }
    return idx.get(key)
  }
  const origin=put(bits[0]),point=put(bits[markers])
  const top=put(focus(markers|signal,d,q))
  for(const i of Y) delayed.push(put(focus(bit(i)|signal,d,q)))
  low.push([point,point,0])
  for(const m of masks.slice(1)) {
    const live=m&outside, proper=live && live!==outside
    if (!live && (m&signal)) continue
    if (live===outside && full(m)) continue
    const w=weight(m)
    const base=proper&&!full(m)?put(bits[m]):null
    if (base!==null) hard.push([m,null,base])
    for(const i of active(m)) {
      let cutoff=live?(proper?c:b):full(m)?c:b
      const aim=i===d && w===2 && proper?q:cutoff-w
      const row=put(focus(m,i,aim))
      if (w===1) free.push(row)
      if (proper) hard.push([m,i,row])
      if (!full(m)) low.push([base??row,row,aim-(b-w)])
      if (proper||!live) high.push([base??row,row,aim-(c-w)])
    }
  }
  const A=(bit(h)-1)*(bit(k)-1)+h*(bit(h)-2)*(bit(k)-1)+k*bit(k)*(bit(h)-1)+h*(bit(h-1)-1)
  const conjecture=A+h+3+(bit(k)-2)*(bit(h+1)+2*h+k-1)
  assert.equal(rows.length,conjecture)
  assert.equal(Math.max(...rows.flat()),q)
  function decide(rs) {
    const hit=(tests,cut)=>tests.some(([r,s,delta])=>rs[r]<=cut && rs[s]<=cut+delta)
    if (rs[origin] || !hit(low,b)) return false
    if (free.some(i=>!rs[i]) || rs[top]<q) return true
    return delayed.some(i=>rs[i]<q) && (rs[point]>b || hit(high,c))
  }
  let total=0,yes=0,isolated=0
  function test(z) {
    const ask=compile(z,D), replies=rows.map(ask)
    const expected=direct(z)
    assert.equal(decide(replies),expected,JSON.stringify({h,k,D,z}))
    total++
    yes+=Number(expected)
    return {expected,replies}
  }
  const axis=join(Y.map(p)),peak=join(I.map(p)),inner=reference(M)
  const wire=gate(M,p(d)),ref=reference(I)
  const marked=m=>active(m).reduce((a,i)=>imax(plus(a),p(i)),plus(peak))
  const all=masks.map(marked)
  function omit(m) {return join([price(I),...all.filter((_,j)=>m!==j)])}

  // Test actual level pairs at every proper outside support. A cheap
  // omission can be masked on strict supersets. A separate high edit
  // hides behind one costly free axis and a common floor on live rows.
  for(const [m,i,index] of hard) {
    let left,right
    if (i===null) {
      const extra=join(I.filter(j=>!(m&bit(j))).map(p))
      const base=max(omit(m),imax(num(c),extra))
      const cover=z=>join([inner,gate(M,num(c)),imax(z,axis)])
      left=cover(base)
      right=cover(max(base,gate(active(m),num(c))))
    } else {
      const unused=Y.find(j=>!(m&bit(j)))
      const guard=join(I.filter(j=>j!==d&&j!==unused).map(p))
      const other=join(I.filter(j=>j!==i).map(p))
      const edit=max(omit(m),plus(bump(I,other)))
      const shield=z=>max(imax(join([inner,wire,imax(max(z,num(c)),axis)]),guard),
        imax(plus(p(unused),c),p(unused)))
      left=shield(edit)
      right=shield(ref)
    }
    const a=test(left),z=test(right)
    assert.ok(a.expected && !z.expected,JSON.stringify({h,k,D,m,i}))
    assert.deepEqual(a.replies.flatMap((v,j)=>v===z.replies[j]?[]:[j]),[index])
    isolated++
  }
  for(let r=0;r<samples;r++) {
    const a=generate(U,D,5), y=p(roll(d))
    test(a)
    test(imax(a,y))
    test(max(join(seq(d).map(p)),imax(a,y)))
  }
  return {h,k,D,count:rows.length,total,yes,isolated}
}

for(const [h,k] of [[1,2],[1,3],[2,2],[3,2],[2,3],[1,4]]) {
  for(const D of [h+k+3,h+k+9]) console.log(JSON.stringify(experiment(h,k,D,200)))
}
