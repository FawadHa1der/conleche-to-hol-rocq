// Two independent copies of the support-and-winner construction.
// Evaluate the nested imax expressions. No level oracle or Rocq data.
import assert from 'node:assert/strict'

const slots = d => Array.from({length:d}, (_,i) => i)
const imax = (x,y) => y ? Math.max(x,y) : 0
const gate = (xs,z) => xs.reduce(imax,z)
const bump = (xs,z) => xs.reduce((x,y) => Math.max(x,imax(x+1,y)),z)
const masks = d => slots(2**d).map(w => slots(d).filter(i => (w >> i)&1))
const weight = xs => xs.filter(Boolean).length

// Use two best mark values to obtain all single omissions in linear time.
function prices(xs, masks) {
  const peak = Math.max(...xs), bare = bump(xs,peak)
  let first = bare, next = bare, best = -1
  for (const [w,on] of masks.entries()) {
    let y = peak+1
    for (const i of on) y = imax(y+1,xs[i])
    if (y > first) { next = first; first = y; best = w }
    else next = Math.max(next,y)
  }
  const guards = xs.map((_,i) => 1+bump(xs,Math.max(0,...xs.filter((_,j) => i!==j))))
  return {
    ref:imax(bare+1,peak),
    edit:(w,i) => imax(Math.max(w===best ? next : first,guards[i]),peak)
  }
}
const stats = {splits:0, rows:0, outer:0, inner:0, witnesses:0}
function simulate(h,k) {
  ++stats.splits
  const u=h+k+1, b=u+1, all=masks(u), local=masks(h)
  const missing = on => on.filter(i=>i<h).length<h
  const outer = all.flatMap((on,w) =>
    missing(on) && on.some(i=>h<=i && i<h+k) ? on.map(i=>[w,i]) : [])
  const inner = local.flatMap((on,w) => missing(on) ? on.map(i=>[w,i]) : [])
  assert.equal(BigInt(outer.length+inner.length),score(h,k))
  const total = outer.length+inner.length
  let checks=0
  function visit(xs, focus) {
    ++stats.rows
    const m=xs.slice(0,h), t=xs[u-1], o=Math.max(0,...xs.slice(h,h+k))
    const a=prices(xs,all), z=prices(m,local)
    const high=gate(m,b+1)
    const wrap=y => Math.max(imax(y,o),high)
    const input=Math.max(wrap(a.ref),z.ref)
    const output=Math.max(b,input,gate(m,t))
    assert.ok(input>b || output<=b)
    if (o) assert.ok(z.ref<a.ref)
    let found=-1
    function measure(i,y) {
      if (y===input) return
      assert.equal(found,-1)
      assert.equal(y,input-1)
      found=i
    }
    for (const [j,[w,i]] of outer.entries())
      measure(j, Math.max(wrap(a.edit(w,i)),z.ref))
    for (const [j,[w,i]] of inner.entries())
      measure(j+outer.length, Math.max(wrap(a.ref),z.edit(w,i)))
    const active = o ? xs : m, top=Math.max(...active)
    const disclosed=m.includes(0) && top>0 && active.indexOf(top)===active.lastIndexOf(top)
    assert.equal(found!==-1,disclosed)
    if (found>=0) {
      assert.equal(found<outer.length,o>0)
      ++stats[o?'outer':'inner']
    }
    if (focus!==undefined) {
      assert.equal(found,focus)
      assert.equal(input,b+1)
      assert.equal(output,b+1)
      ++stats.witnesses
      ++checks
    }
    return {input,output,high,t}
  }

  if (u<=5) {
    const width=u+3
    for (let j=0;j<width**u;++j)
      visit(slots(u).map(i=>Math.floor(j/width**i)%width))
  } else {
    for (const on of all) {
      const xs=slots(u).map(i=>Number(on.includes(i)))
      visit(xs)
      for (const i of on) {
        xs[i]=3*u+i
        visit(xs)
        xs[i]=1
      }
    }
  }
  for (const [j,[w,i]] of [...outer,...inner].entries()) {
    const xs=slots(u).map(s=>(w>>s)&1)
    xs[i]=b-weight(xs)
    visit(xs,j)
  }
  assert.equal(checks,total)
  // A signal-sensitive guard imax(high,t) would charge the whole
  // signal and destroy this escape.
  const ray=visit(slots(u).map(i=>i<h ? 1 : i===u-1 ? b+100 : 0))
  assert.equal(ray.input,b+1)
  assert.equal(ray.output,ray.t)
  assert.equal(imax(ray.high,ray.t),ray.output)
}

function score(h,k) {
  const H=BigInt(h), K=BigInt(k)
  const a=(1n<<H)-1n, b=(1n<<K)-1n
  return a*b + H*(a-1n)*b + K*(b+1n)*a + H*((1n<<(H-1n))-1n)
}
for (let u=2;u<=8;++u) for (let h=1;h<u;++h) simulate(h,u-h-1)
if (process.argv.includes('--check')) assert.deepEqual(stats,
  {splits:28,rows:159820,outer:28917,inner:16864,witnesses:7364})
console.log(stats)
let splits=0
for (let u=2;u<=513;++u) {
  const winners=[]
  let best=-1n
  for (let h=1;h<u;++h) {
    ++splits
    const k=u-1-h, y=score(h,k)
    if (y>best) { best=y; winners.length=0 }
    if (y===best) winners.push(h)
  }
  const shift = u%2 ? u>=5 : u>=18
  assert.deepEqual(winners,[Math.floor(u/2)+Number(shift)])
  if ([3,5,13,16,17,18,19].includes(u)) console.log({u,h:winners[0],best})
}
assert.equal(splits,131328)
console.log({splits})
