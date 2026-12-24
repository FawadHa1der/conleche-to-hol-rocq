// Independent finite tests. No proof objects, LeanPort files or third-party
// packages are read. Compare one saturated point per mask with direct grids.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i) => i)
const zero = {op:'0', depth:0}
const slot = i => ({op:'x', i, depth:0})
const succ = a => ({op:'s', a, depth:a.depth+1})
const binary = op => (a,b) => ({op,a,b,depth:Math.max(a.depth,b.depth)})
const max = binary('max'), imax = binary('imax')
const [x,y,z,w] = range(4).map(slot)
const im = (a,b) => b === 0 ? 0 : Math.max(a,b)

function evalLevel(e,xs) {
  switch (e.op) {
    case '0': return 0
    case 'x': return xs[e.i]
    case 's': return 1+evalLevel(e.a,xs)
    case 'max': return Math.max(evalLevel(e.a,xs),evalLevel(e.b,xs))
    case 'imax': return im(evalLevel(e.a,xs),evalLevel(e.b,xs))
    default: throw Error(e.op)
  }
}

// Collect parameters which can affect zero tests on input paths.
// Traverse the right child of imax with its zero status requested.
// Its left child affects the value but never the zero status.
function guards(e,needZero=false,out=new Set()) {
  switch (e.op) {
    case 'x': if (needZero) out.add(e.i); break
    case 's': guards(e.a,false,out); break
    case 'max': guards(e.a,needZero,out); guards(e.b,needZero,out); break
    case 'imax': guards(e.a,false,out); guards(e.b,true,out); break
  }
  return [...out]
}

function corners(d,u,budget,cap,ids) {
  return range(2**ids.length).map(mask => {
    const point=Array(d).fill(cap)
    for (const [j,i] of ids.entries()) if (mask & 2**j) point[i]=0
    // Freeze the guard decisions before intersecting any bounds. In
    // particular, an unmarked coordinate may later be forced to zero.
    const probe=point.map(x=>Number(x>0))
    function constrain(e,k) {
      switch (e.op) {
        case 'x': point[e.i]=Math.min(point[e.i],Math.max(0,budget-k)); break
        case 's': constrain(e.a,k+1); break
        case 'imax': if (evalLevel(e.b,probe)===0) break
        // fall through
        case 'max': constrain(e.a,k); constrain(e.b,k); break
      }
    }
    constrain(u,0)
    return point
  })
}

function grid(d,cap,visit) {
  const xs=Array(d)
  function walk(i) {
    if (i===d) return visit(xs)
    for (xs[i]=0;xs[i]<=cap;xs[i]++) walk(i+1)
  }
  walk(0)
}

const counts={rows:0,queries:0,gridPoints:0,candidates:0,dominated:0,
  success:0,needsZero:0,offBudget:0,demands:0,formulas:0,formulaQueries:0,
  byModels:[0,0,0,0,0],extraUnpadded:0}

function compare(d,u,v,q) {
  const ids=guards(u), budget=q ?? 1+u.depth, cap=q===null ? 2+u.depth+v.depth : q+1
  const ys=corners(d,u,budget,cap,ids)
  const hits=(a,b) => q===null ? a+v.depth<b : a<=q && q<b
  for (const point of ys) {
    assert.equal(point.length,d)
    assert.ok(point.every(c=>Number.isInteger(c) && c>=0 && c<=cap))
  }
  const feasible=ys.map(point=>evalLevel(u,point)<=budget)
  const success=ys.map(point=>hits(evalLevel(u,point),evalLevel(v,point)))
  const found=success.some(Boolean)
  counts.queries++
  counts.candidates+=ys.length
  counts.gridPoints+=(cap+1)**d
  if (found) counts.success++
  if (found && !success[0]) counts.needsZero++
  let direct=false, outside=false
  grid(d,cap,xs=>{
    const a=evalLevel(u,xs), b=evalLevel(v,xs)
    const hit=hits(a,b)
    if (!hit && a>budget) return
    let mask=0
    for (let j=0;j<ids.length;j++) if (xs[ids[j]]===0) mask+=2**j
    if (hit) {
      direct=true
      // Even a gap witness outside the chosen budget should lead to a
      // successful point on the same mask, since pulsing preserves zeros.
      assert.ok(success[mask])
      if (a>budget) outside=true
    }
    if (a>budget) return
    assert.ok(feasible[mask])
    for (let i=0;i<d;i++) assert.ok(xs[i]<=ys[mask][i])
    counts.dominated++
  })
  if (outside) counts.offBudget++
  assert.equal(found,direct)
  return found
}

function profile(d,u,v) {
  counts.rows++
  return [0,1,2,3,null].map(q=>compare(d,u,v,q))
}

// Exhaust every ordered pair on two slots through four nodes per level.
const bySize=[[],[zero,x,y]]
for (let n=2;n<=4;n++) {
  const terms=bySize[n-1].map(succ)
  for (let i=1;i<n-1;i++) for (const a of bySize[i]) for (const b of bySize[n-i-1])
    terms.push(max(a,b),imax(a,b))
  bySize.push(terms)
}
const small=bySize.flat()
for (const u of small) for (const v of small) profile(2,u,v)

// Repeated, nested and permanently active guards. A successor can hide
// its argument from an outer test while leaving inner tests relevant.
assert.deepEqual(guards(imax(x,imax(y,z))),[2])
assert.deepEqual(guards(max(imax(x,y),imax(succ(x),y))),[1])
assert.deepEqual(guards(imax(x,succ(imax(z,w)))),[3])
assert.deepEqual(guards(imax(x,max(y,succ(z)))),[1])
// The masks can duplicate a point, or propose an infeasible point.
// Evaluating the final inequalities is essential.
assert.deepEqual(corners(2,max(x,imax(x,y)),0,1,[1]),[[0,0],[0,0]])
assert.deepEqual(corners(2,imax(succ(succ(x)),y),1,2,[1]),[[0,1],[2,0]])
assert.deepEqual(profile(2,imax(x,y),x),[true,true,true,true,true])
assert.deepEqual(profile(2,max(x,y),x),[false,false,false,false,false])
assert.deepEqual(profile(2,x,succ(x)),[true,true,true,true,false])
assert.deepEqual(profile(2,succ(succ(zero)),x),[false,false,true,true,true])
profile(4,max(imax(succ(x),y),imax(succ(succ(y)),z)),imax(max(x,z),w))
profile(4,imax(x,succ(imax(z,w))),imax(y,imax(x,z)))
profile(4,imax(x,max(y,succ(z))),imax(w,imax(w,z)))
const wide=corners(100,y,122,123,guards(y))
assert.equal(wide.length,1)
assert.equal(wide[0][1],122)
assert.equal(wide[0][99],123)

// Fixed seed, including sparse and unused universe slots. Keep depth
// finite so that even the escape grid can be traversed in full.
let state=0xdefaced
function pick(n) {
  state=(Math.imul(1664525,state)+1013904223)>>>0
  return Math.floor((state/2**32)*n)
}
function grow(d,n) {
  if (!n) return pick(5) ? slot(pick(d)) : zero
  switch (pick(6)) {
    case 0: return grow(d,0)
    case 1: return succ(grow(d,n-1))
    case 2: return max(grow(d,n-1),grow(d,n-1))
    default: return imax(grow(d,n-1),grow(d,n-1))
  }
}
for (const d of [1,3,4,5]) for (let i=0;i<40;i++) profile(d,grow(d,4),grow(d,4))

// Literal 2*i means positive, 2*i+1 negative. Slot zero is the signal.
function wall(d) {
  let u=zero
  for (let i=0;i<d;i++) {
    const p=slot(1+2*i), n=slot(2+2*i)
    u=max(max(p,imax(succ(p),n)),u)
  }
  return u
}
function output(f) {
  return max(succ(zero),f.reduceRight((g,c)=>
    imax(g,c.reduce((a,l)=>max(a,slot(1+l)),zero)),x))
}
const lit=(a,i) => 2*i+Number(!(a & 2**i))
const encode=(d,a) => [2,...range(d).flatMap(i=>lit(a,i)%2 ? [0,1] : [1,0])]
const pad=d => range(d).map(i=>[2*i,2*i+1])
const catalog=d => corners(1+2*d,wall(d),1,2,guards(wall(d)))
for (let d=0;d<=7;d++) {
  const points=catalog(d)
  assert.equal(guards(wall(d)).length,d)
  assert.equal(points.length,2**d)
  for (const a of range(2**d)) {
    let v=succ(succ(zero))
    for (let i=0;i<d;i++) v=imax(v,slot(1+lit(a,i)))
    const unique=points.filter(xs=>evalLevel(wall(d),xs)<=1 && evalLevel(v,xs)>1)
    assert.deepEqual(unique,[encode(d,a)])
    counts.demands++
  }
}

// Direct profiles on clause lists, including repetitions and empty clauses.
for (let d=0;d<=3;d++) for (let k=0;k<12;k++) {
  const f=range(pick(7)).map(()=>range(d ? pick(6) : 0).map(()=>pick(2*d)))
  const models=range(2**d).filter(a=>f.every(c=>c.some(l=>lit(a,l>>1)===l)))
  const later=f.every(c=>c.length>0)
  assert.deepEqual(profile(1+2*d,wall(d),output(f)),[true,models.length>0,later,later,later])
  const padded=output([...pad(d),...f])
  const solutions=[]
  grid(1+2*d,2,xs=>{
    if (evalLevel(wall(d),xs)<=1 && evalLevel(padded,xs)>1) solutions.push([...xs])
  })
  assert.deepEqual(solutions.sort(),models.map(a=>encode(d,a)).sort())
}

// A positive certificate from the standalone Rocq VM run for
// (p0 or not p1) and (not p0). Check its shape and every comparison
// directly, with no call to the mask search.
const choice=output([[0,3],[1]])
function verifyChoice(ts) {
  const qs=[null,0,1], u=wall(2)
  return ts.length===qs.length && qs.every((q,i)=>{
    const [row,xs]=ts[i], cap=q===null ? 2+u.depth+choice.depth : q+1
    if (row!==0 || xs.length!==5 || xs.some(c=>!Number.isInteger(c) || c<0 || c>cap)) return false
    const a=evalLevel(u,xs), b=evalLevel(choice,xs)
    return q===null ? a+choice.depth<b : a<=q && q<b
  })
}
const evidence=[[0,[4,1,2,1,2]],[0,[1,0,0,0,0]],[0,[2,0,1,0,1]]]
assert.ok(verifyChoice(evidence))
assert.ok(!verifyChoice(evidence.slice(0,2)))
assert.ok(!verifyChoice([...evidence,evidence[0]]))
for (const wrong of [[1,[2,0,1,0,1]],[0,[2,0,1,0]],[0,[3,0,1,0,1]],[0,[2,1,0,1,0]]])
  assert.ok(!verifyChoice([evidence[0],evidence[1],wrong]))

// All sets of clauses on two Boolean variables. Evaluate gates by
// adding one clause at a time, then add both tautologies separately.
// Compare *counts*, including multiplicity on the full unpadded grid.
const size=2**16
const truth=new Uint8Array(size), candidates=new Uint8Array(size)
const plain=new Uint8Array(size), padded=new Uint8Array(size)
const lowIndex=i => 31-Math.clz32(i & -i)
for (let a=0;a<4;a++) {
  const bits=2**lit(a,0)+2**lit(a,1)
  let bad=0
  for (let c=0;c<16;c++) if (!(bits & c)) bad+=2**c
  for (let f=0;f<size;f++) if (!(bad & f)) truth[f]++
}
function accumulate(xs,q,tally,withPad=false) {
  const a=evalLevel(wall(2),xs)
  if (q!==null && a>q) return
  const c=new Uint8Array(16), g=new Uint8Array(size)
  for (let m=1;m<16;m++) c[m]=Math.max(c[m&(m-1)],xs[1+lowIndex(m)])
  g[0]=xs[0]
  for (let f=0;f<size;f++) {
    if (f) g[f]=im(g[f&(f-1)],c[lowIndex(f)])
    const b=Math.max(1,g[f])
    if (q===null ? a+1<b : q<b) tally[f]++
    if (withPad && im(im(g[f],c[12]),c[3])>1) padded[f]++
  }
}
for (const q of [0,1,2,3,null]) {
  const tally=q===1 ? candidates : new Uint8Array(size)
  const points=corners(5,wall(2),q ?? 2,q===null ? 4 : q+1,guards(wall(2)))
  for (const xs of points) accumulate(xs,q,tally)
  for (let f=0;f<size;f++) {
    const yes=q===0 ? true : q===1 ? truth[f]>0 : (f & 1)===0
    assert.equal(tally[f]>0,yes)
    counts.formulaQueries++
  }
}
grid(5,2,xs=>accumulate(xs,1,plain,true))
for (let f=0;f<size;f++) {
  assert.equal(candidates[f],truth[f])
  assert.equal(padded[f],truth[f])
  assert.ok(plain[f]>=truth[f])
  if (plain[f]>truth[f]) counts.extraUnpadded++
  counts.formulas++
  counts.byModels[truth[f]]++
}
assert.equal(plain[0],9)
assert.equal(padded[0],4)
if (process.argv.includes('--check')) {
  assert.deepEqual(counts,{
    rows:7271, queries:36355, gridPoints:3214095, candidates:46825,
    dominated:672743, success:18217, needsZero:839, offBudget:1193,
    demands:255, formulas:65536, formulaQueries:327680, byModels:[53376,8704,2816,512,128],
    extraUnpadded:942
  })
  console.log('Guard checks passed on 36355 queries, 255 demands and 65536 two-variable clause sets.')
} else {
  console.log(counts)
}
