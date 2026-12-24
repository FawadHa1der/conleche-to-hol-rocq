// Independent numerical experiment for the extra zero-cut query.
// The finite family is r, every ordinary edit (including dropping
// the guard), and the pointwise max with 1 of each of these levels.
// No Rocq values or query partitions are read from disk.
import assert from 'node:assert/strict'

const range=n => Array.from({length:n},(_,i) => i)
const imax=(a,b) => b ? Math.max(a,b) : 0
const lift=a => Math.max(1,a)
const bump=(xs,start) => xs.reduce((y,x) => Math.max(y,imax(y+1,x)),start)
const bit=i => 1n<<BigInt(i)
const stats={splits:0,rows:0,zero:0,flat:0,exposed:0,columns:0,last:0,
  games:0,states:0,omit:0,projected:0,outside:0,noGap:0}

// Re-evaluate the single-omission expressions on a block of coordinates.
function block(d,allowed) {
  const marks=range(2**d).map(w => range(d).filter(i => w & (1<<i)))
  const edits=marks.flatMap((on,w) => allowed(on) ? on.map(i => ({w,i,on})) : [])
  function read(xs) {
    const peak=Math.max(...xs), base=bump(xs,peak)
    const mark=marks.map(on => on.reduce((p,i) => imax(p+1,xs[i]),peak+1))
    const omit=mark.map((_,i) => {
      const save=mark[i]
      mark[i]=base
      const cost=Math.max(...mark)
      mark[i]=save
      return cost
    })
    const other=xs.map((_,i) => 1+bump(xs,Math.max(0,...xs.filter((_,j) => i!==j))))
    return {ref:imax(base+1,peak),
      values:edits.map(({w,i}) => imax(Math.max(omit[w],other[i]),peak))}
  }
  return {edits,read}
}

function family(h,k) {
  const n=h+k+1, b=n+1
  const outer=block(n,on => on.filter(i => i<h).length<h &&
                             on.some(i => i>=h && i<n-1))
  const inner=block(h,on => on.length<h)
  const batch=[range(n).map(i => Number(i<h))]
  for (const {on,i} of [...outer.edits,...inner.edits]) {
    const xs=range(n).map(j => Number(on.includes(j)))
    xs[i]=b-on.length
    batch.push(xs)
  }
  function query(xs) {
    const m=xs.slice(0,h), o=Math.max(0,...xs.slice(h,-1))
    const R=outer.read(xs), L=inner.read(m), high=m.reduce(imax,b+1)
    const drop=Math.max(imax(R.ref,o),L.ref)
    const r=Math.max(high,drop)
    const ordinary=[r,drop,
      ...R.values.map(y => Math.max(imax(y,o),L.ref,high)),
      ...L.values.map(y => Math.max(imax(R.ref,o),y,high))]
    const v=Math.max(b,r,m.reduce(imax,xs.at(-1)))
    return {v,answers:ordinary.concat(ordinary.map(lift))}
  }
  return {batch,query,b,n}
}

// Solve the adaptive game exactly on the observed binary partitions.
// A state is a bitset of hypotheses still consistent with the transcript.
// Every nonconstant query on the state gives two proper subsets.
function minimax(splits,yes) {
  const costs=new Map()
  function cost(state) {
    if (!(state & yes) || !(state & ~yes)) return 0
    if (costs.has(state)) return costs.get(state)
    let best=Infinity
    for (const mask of splits) {
      const left=state & mask
      if (!left || left===state) continue
      best=Math.min(best,1+Math.max(cost(left),cost(state^left)))
    }
    costs.set(state,best)
    ++stats.states
    return best
  }
  return cost
}

function score(h,k) {
  const a=2**h-1, c=2**k-1
  return a*c+h*(a-1)*c+k*(c+1)*a+h*(2**(h-1)-1)+2
}

function test(h,k) {
  ++stats.splits
  const {batch,query,b,n}=family(h,k)
  const m=batch.length, width=m+1
  assert.equal(m+1,score(h,k))
  const columns=new Set()
  const writeMask=answers => answers.reduce((s,x,i) =>
    x===answers[0] ? s : s|bit(i),0n)
  const half=bit(width)-1n, lifted=half<<BigInt(width)
  const yes=half^1n, all=half|lifted
  function visit(xs) {
    ++stats.rows
    const {v,answers}=query(xs)
    const r=answers[0]
    assert.ok(v<=b || r>b)
    for (let i=0;i<width;i++) {
      assert.ok(answers[i]<=r)
      assert.equal(answers[i]===0,r===0)
      assert.equal(answers[i+width],r===0 ? 1 : answers[i])
    }
    // Every monotone candidate crossing b here must also cross at
    // some dominated batch point. This check includes all tied peaks.
    if (v>b) {
      assert.ok(batch.some(w => w.every((y,i) => y<=xs[i])))
      ++stats.projected
    }
    // Two controls beyond the finite adversarial family.
    // The first can exceed r, but stays under max(b+1,r).
    // The second breaks the escape: v never exceeds max(q,b+1).
    assert.ok(imax(b+1,xs[0])<=Math.max(b+1,r))
    assert.ok(v<=Math.max(answers[1],xs[n-1],b+1))
    const mask=writeMask(answers)
    if (r===0) {
      ++stats.zero
      assert.equal(mask,lifted)
    } else if (!mask) ++stats.flat
    else {
      ++stats.exposed
      const low=mask & half
      assert.ok(low && !(low & (low-1n)))
      assert.equal(mask,low | (low<<BigInt(width)))
    }
    if (mask) columns.add(mask)
    return {answers,v,mask}
  }
  const alphabet=n<=5 ? range(b+2) : [0,1,b+1]
  for (let q=0;q<alphabet.length**n;q++) {
    let t=q
    const xs=range(n).map(() => {
      const x=alphabet[t%alphabet.length]
      t=Math.floor(t/alphabet.length)
      return x
    })
    visit(xs)
  }
  const origin=visit(range(n).fill(0))
  const probes=batch.map(visit)
  const ray=batch[0].slice()
  ray[n-1]=1000
  const escape=visit(ray)
  assert.equal(escape.v,1000)
  assert.ok(escape.answers.every(y => y<=b+1))
  // Checking only the origin and b can fail outside the promise.
  // For q=max(drop,t) these both pass, while the preceding inequality
  // blocks the next cut and every higher one.
  assert.equal(origin.answers[1],0)
  assert.ok(Math.max(probes[0].answers[1],batch[0][n-1])<=b && probes[0].v>b)
  assert.ok(Math.max(escape.answers[1],ray[n-1])>b+1)
  ++stats.noGap
  if (h>=2) {
    // The same batch works more broadly when q<=max(b+1,r).
    // q=imax(b+1,first marker) exceeds r on a singleton support.
    const unit=range(n).map(i => Number(i===0))
    assert.ok(imax(b+1,unit[0])>query(unit).answers[0])
    assert.equal(imax(b+1,0),0)
    assert.ok(batch.some((w,i) => imax(b+1,w[0])<=b && probes[i].v>b))
    assert.equal(imax(b+1,ray[0]),b+1)
    ++stats.outside
  }
  assert.equal(columns.size,m+1)
  stats.columns+=columns.size

  // Fixed upper batch. The numerical crossings at b alone give false
  // positives for every lifted edit, while the origin rejects them.
  for (let i=0;i<2*width;i++) {
    const cut=probes.some(({answers,v}) => answers[i]<=b && v>b)
    assert.equal(cut,i%width!==0)
    assert.equal(origin.answers[i]===0 && cut,Boolean(yes & bit(i)))
  }
  for (let i=1;i<=m;i++) {
    const pair=bit(i)|bit(width+i)
    assert.equal(probes[i-1].mask,pair)
    // Suppose edit i is the last unseen one on r's history. Its lift
    // agrees with it even on that last read. The origin separates them
    // but leaves all ordinary edits consistent with the reference.
    const final=probes[i-1].answers
    assert.equal(final[i],final[width+i])
    assert.notEqual(final[i],final[0])
    assert.equal(origin.answers[i],origin.answers[0])
    assert.notEqual(origin.answers[i],origin.answers[width+i])
    ++stats.last
  }
  if (n<=4) {
    ++stats.games
    const cost=minimax(columns,yes)
    assert.equal(cost(all),m+1)
    assert.equal(cost(half),m)
    // Negative control. Without even one lifted edit, an adaptive
    // strategy can defer that edit to last and save the origin probe.
    for (let i=1;i<=m;i++) {
      assert.equal(cost(all^bit(width+i)),m)
      ++stats.omit
    }
    assert.equal(minimax([...columns].filter(q => q!==lifted),yes)(all),Infinity)
    console.log({n,h,k,ordinary:m,withLifts:cost(all)})
  }
}

for (let n=2;n<=6;n++) for (let h=1;h<n;h++) test(h,n-h-1)
console.log(stats)

if (process.argv.includes('--check')) {
  assert.equal(score(9,7),1107980)
  assert.deepEqual(stats,{splits:15,rows:143162,zero:100,flat:111173,
    exposed:31889,columns:770,last:755,games:6,states:766149,
    omit:46,projected:140999,outside:10,noGap:15})
}
