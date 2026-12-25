// Experimental two-round observer for k=1. Level generation and the
// independent support oracle follow outside.mjs, retained there verbatim.
// The decoder receives replies only, never the hidden expression.
import assert from 'node:assert/strict'
const seq=n=>Array.from({length:n},(_,i)=>i)
const bit=i=>2**i
const weight=m=>m?1+weight(m&(m-1)):0
const zero=['const',0], num=n=>['const',n], p=i=>['param',i]
const plus=(x,n=1)=>['add',x,n], max=(x,y)=>['max',x,y], imax=(x,y)=>['imax',x,y]
const join=xs=>xs.reduce(max,zero)
let seed=0x31c0ffee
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
  assert.ok(h>=1 && k===1 && D>=c)
  const I=seq(U),M=seq(h)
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

  const budget=3*markers+h*(markers-1)+h*(2**(h-1)-1)+2
  const origin=bits[0], point=bits[markers]
  const first=[focus(outside|signal,d,q),focus(markers|signal,d,q)]
  const axes=seq(d).map(i=>bits[bit(i)])
  const markersOnly=[], ordinary=[]
  for(const m of masks.slice(1)) {
    if(!(m&outside) && (m&signal)) continue
    if(full(m) && (m&outside)) continue
    for(const i of active(m)) {
      const row=focus(m,i,b-weight(m))
      if(!(m&outside)) markersOnly.push(row)
      if(!full(m) && m!==(outside|signal)) ordinary.push(row)
    }
  }
  assert.equal(ordinary.length+2,budget-2)
  const routes=[0,0,0,0],positives=[0,0,0,0]
  // The entire second list is fixed by the two replies from round one.
  function second([y,m]) {
    if(m>=q && y>=q)
      return [0,axes,vs=>vs.includes(0)]
    if(m<=b || y<=b)
      return [1,[origin],([o])=>o===0]
    if(m<q) {
      const i=y<=q+2 ? d : h
      const pick=focus(outside|signal,i,b-2)
      return [2,[origin,pick,...ordinary],([o,...rs])=>o===0 && rs.some(r=>r<=b)]
    }
    return [3,[origin,point,...markersOnly],
      ([o,p,...rs])=>o===0 && ((p<=b && y<=c) || rs.some(r=>r<=b))]
  }
  function test(z) {
    const evalAt=compile(z,D)
    const [i,rows,decide]=second(first.map(evalAt))
    assert.ok(first.length+rows.length<=budget)
    assert.ok(rows.every(r=>r.every(n=>n<=q && n>=0)))
    const result=decide(rows.map(evalAt))
    const target=direct(z)
    assert.equal(result,target,JSON.stringify({h,k,D,z,first:first.map(evalAt),i}))
    routes[i]++
    positives[i]+=Number(result)
  }
  const expensive=i=>imax(plus(p(i),c),p(i))
  const pointPeak=join(M.map(p))
  for(let n=0;n<samples;n++) {
    const t=generate(U,D,4)
    test(t)
    test(max(t,expensive(h)))
    test(max(t,expensive(0)))
    test(max(imax(t,p(h)),imax(p(d),pointPeak)))
    test(max(imax(plus(p(h),b),p(h)),imax(p(d),pointPeak)))
    test(max(imax(plus(p(h),c),p(h)),imax(p(d),pointPeak)))
  }
  // Both ways of ignoring the round-one reply fail. Keep these checks
  // separate from the sampled counts above.
  if(h===1 && D===5) {
    for(const [a,t,chosen] of [[2,3,h],[3,2,d]]) {
      const z=max(imax(plus(p(0),4),p(0)),imax(max(plus(p(h),a),plus(p(d),t)),p(h)))
      const evalAt=compile(z,D), replies=first.map(evalAt)
      const [j,rows,decide]=second(replies)
      assert.equal(j,2)
      assert.ok(direct(z) && decide(rows.map(evalAt)))
      assert.deepEqual(rows[1],focus(outside|signal,chosen,2))
      const wrong=rows.slice()
      wrong[1]=focus(outside|signal,chosen===d?h:d,2)
      assert.equal(decide(wrong.map(evalAt)),false)
    }
  }
  assert.ok(routes.every(x=>x>0))
  return {h,D,budget,routes,positives}
}
for(let h=1;h<=5;h++) for(const D of [h+4,h+9])
  console.log(JSON.stringify(experiment(h,1,D,250)))
