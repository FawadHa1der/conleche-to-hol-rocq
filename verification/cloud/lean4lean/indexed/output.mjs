// Evaluate actual max/imax edits on finite grids, independently of
// Rocq and the previous scripts. Minimax uses the numerical partitions
// of the sampled instances. Only the proofs range over all queries.
import assert from 'node:assert/strict'

const range=n => Array.from({length:n},(_,i) => i)
const peak=xs => Math.max(0,...xs)
const imax=(x,y) => y ? Math.max(x,y) : 0
const bump=(xs,z) => xs.reduce((a,b) => Math.max(a,imax(a+1,b)),z)
const bit=i => 1n<<BigInt(i)
const stats={splits:0,rows:0,feasible:0,outputProbes:0,edits:0,
  zeros:0,signals:0,exposedInputs:0,exposedOutputs:0,
  pairedGames:0,outputGames:0,states:0}

function block(n,eligible) {
  const masks=range(2**n).map(w => range(n).filter(i => (w>>i)&1))
  const labels=range(masks.length).filter(w => eligible(masks[w]))
  const supports=labels.map(w => masks[w])
  const winners=labels.flatMap(w => masks[w].map(i => [w,i]))
  function read(xs) {
    const p=peak(xs), bare=bump(xs,p)
    const costs=masks.map(on => on.reduce((y,i) => imax(y+1,xs[i]),p+1))
    const bonus=labels.map(w => imax(costs[w]+1,p))
    const others=xs.map((_,i) => bump(xs,peak(xs.filter((_,j) => i!==j)))+1)
    const order=range(costs.length).sort((a,b) => costs[b]-costs[a])
    const edits=winners.map(([w,i]) => {
      const best=costs[order[Number(order[0]===w)]]
      return imax(Math.max(best,bare,others[i]),p)
    })
    return {ref:imax(bare+1,p),bonus,edits}
  }
  return {read,supports,winners:winners.map(([w,i]) => [masks[w],i])}
}

// All observed columns are binary. A column mask marks the entries
// differing from the reference. Each query splits a state in two.
function partition(columns,values) {
  assert.ok(new Set(values).size<=2)
  let mask=0n
  for (let i=1;i<values.length;i++) if (values[i]!==values[0]) mask|=bit(i)
  if (mask) columns.add(mask)
}
function minimax(columns,yes) {
  const memo=new Map()
  function cost(s) {
    if (!(s&yes) || !(s&~yes)) return 0
    if (memo.has(s)) return memo.get(s)
    let best=Infinity
    for (const mask of columns) {
      const left=s&mask
      if (left && left!==s)
        best=Math.min(best,1+Math.max(cost(left),cost(s^left)))
    }
    memo.set(s,best)
    ++stats.states
    return best
  }
  return cost
}

function test(h,k) {
  ++stats.splits
  const U=h+k+1, b=U+1
  const outer=block(U,on => on.filter(i => i<h).length<h && on.some(i => i>=h && i<U-1))
  const inner=block(h,on => on.length>0 && on.length<h)
  const point=(on,value) => range(U).map(i => on.includes(i) ? value : 0)
  const guard=point(range(h),1)
  const inputs=[guard]
  for (const [on,i] of [...outer.winners,...inner.winners]) {
    const x=point(on,1)
    x[i]=b-on.length
    inputs.push(x)
  }
  const outputs=outer.supports.map(on => point(on,U-on.length))
  for (const on of inner.supports) {
    const x=point(on,U-on.length)
    x[U-1]=b+1
    outputs.push(x)
  }
  const D=inputs.length, E=outputs.length, m=D+E
  if (h===1) outputs.push([...range(U-1).fill(0),b+1])
  const A=2**h-1, B=2**k-1
  assert.equal(D,1+A*B+h*(A-1)*B+k*(B+1)*A+h*(2**(h-1)-1))
  assert.equal(E,2*A*B+A-1)
  const outputColumns=new Set(), pairedColumns=new Set()

  function visit(xs) {
    ++stats.rows
    const markers=xs.slice(0,h), o=peak(xs.slice(h,-1)), t=xs.at(-1)
    const R=outer.read(xs), L=inner.read(markers)
    const gate=z => markers.reduce(imax,z)
    const drop=Math.max(imax(R.ref,o),L.ref)
    const r=Math.max(drop,gate(b+1))
    const floor=Math.max(b,r), v=Math.max(floor,gate(t))
    assert.ok(r>b || v<=b)
    // Canonical feasible points cover every clipped feasible point,
    // independent of the choice of hidden output.
    if (r<=b) {
      ++stats.feasible
      assert.ok(outputs.some(y => y.every((z,i) => z>=Math.min(xs[i],b+1))))
    }
    const us=[drop,...R.edits.map(y => Math.max(imax(y,o),L.ref,gate(b+1))),
      ...L.edits.map(y => Math.max(imax(R.ref,o),y,gate(b+1)))]
    const increases=[...R.bonus.map(y => imax(y,o)),...L.bonus]
    const vs=increases.map(z => Math.max(v,z))
    const deleted=increases.map(z => Math.max(floor,z))
    const uDiff=us.filter(y => y!==r), vDiff=vs.filter(y => y!==v)
    assert.ok(uDiff.length<=1 && vDiff.length<=1)
    stats.exposedInputs+=uDiff.length
    stats.exposedOutputs+=vDiff.length
    // Each positive edit has a lift and a signal-deleted rejection
    // twin. At either neutral query no edit can be seen on that side.
    if (!r) ++stats.zeros
    if (v>floor) ++stats.signals
    for (const u of us) {
      assert.ok(u<=r && r<=u+b+1)
      assert.equal(u===0,r===0)
      assert.equal(Math.max(1,u)===u,r!==0)
    }
    for (let i=0;i<E;i++) {
      assert.ok(increases[i]<=r+1)
      assert.equal(vs[i]===deleted[i],v===floor)
      if (v>floor) assert.equal(vs[i],v)
    }
    // Special one-marker output. It changes no live-outside query.
    const extra=Math.max(v,t)
    if (o || markers.every(Boolean)) assert.equal(extra,v)
    if (U<=4) partition(outputColumns,[v,...vs,...(h===1 ? [extra] : [])])
    if (U<=3) {
      const u=us.concat(range(E).fill(r)), y=range(D).fill(v).concat(vs)
      partition(pairedColumns,[r,...u,...u.map(x => Math.max(1,x)),...u])
      partition(pairedColumns,[v,...y,...y,...range(D).fill(floor),...deleted])
    }
    return {r,v,us,vs,extra,deleted}
  }

  const alphabet=U<=5 ? range(b+2) : [0,1,b+1]
  for (let q=0;q<alphabet.length**U;q++) {
    let d=q
    visit(range(U).map(() => {
      const x=alphabet[d%alphabet.length]
      d=Math.floor(d/alphabet.length)
      return x
    }))
  }
  // Quiet supports at high signal, including full marker ties,
  // probe the distinction between the guarded and deleted outputs.
  for (let p=0;p<2**h;p++) for (const height of [1,b+1,50]) {
    const xs=point(range(h).filter(i => (p>>i)&1),height)
    xs[U-1]=1000
    visit(xs)
  }
  const origin=visit(range(U).fill(0))
  assert.equal(origin.r,0)
  assert.equal(origin.v,b)
  for (const [i,xs] of inputs.entries()) {
    const {us,v}=visit(xs)
    assert.ok(us[i]<=b && b<v)
  }
  for (const [i,xs] of outputs.entries()) {
    const {r,vs,extra}=visit(xs)
    assert.ok(r<=b && b<(i<E ? vs[i] : extra))
    ++stats.outputProbes
  }
  stats.edits+=m
  const ray=visit([...guard.slice(0,-1),1000])
  assert.equal(ray.r,b+1)
  assert.equal(ray.v,1000)
  assert.ok(ray.deleted.every(y => y<1000))

  if (U<=4) {
    const all=bit(outputs.length+1)-1n
    const cost=minimax(outputColumns,all^1n)
    assert.equal(cost(all),outputs.length)
    ++stats.outputGames
  }
  if (U<=3) {
    const yes=bit(m+1)-2n
    const Z=yes<<BigInt(m), S=Z<<BigInt(m)
    const all=1n|yes|Z|S
    const cost=minimax(pairedColumns,yes)
    assert.equal(cost(all),m+2)
    assert.equal(cost(all^Z),m+1)
    assert.equal(cost(all^S),m+1)
    assert.equal(cost(1n|yes),m)
    ++stats.pairedGames
    console.log({U,h,k,outputOnly:outputs.length,paired:cost(all)})
  }
}

for (let U=2;U<=7;U++) for (let h=1;h<U;h++) test(h,U-1-h)
console.log(stats)

if (process.argv.includes('--check')) {
  assert.deepEqual(stats,{splits:21,rows:159539,feasible:4002,outputProbes:810,
    edits:3272,zeros:193,signals:84,exposedInputs:36373,exposedOutputs:51409,
    pairedGames:3,outputGames:6,states:872})
}
