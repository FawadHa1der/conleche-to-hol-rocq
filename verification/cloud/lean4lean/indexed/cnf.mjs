// Independent exhaust on two variables, including empty, contradictory
// and tautological clauses. The only shared convention is parameter order
// [signal, positive 0, negative 0, positive 1, negative 1].
import assert from 'node:assert/strict'

const states = 1 << 16
const lowBitIndex = x => 31-Math.clz32(x & -x)
const imax = (x,y) => y === 0 ? 0 : Math.max(x,y)

// A clause is a four-bit set of literals. A formula is a sixteen-bit
// set of clauses. Direct truth-table evaluator, with assignment counts.
function truthTable() {
  const counts = new Uint8Array(states)
  for (const a of [true,false]) for (const b of [true,false]) {
    const trueLiterals=(a?1:2) | (b?4:8)
    let satisfied=0
    for (let c=0;c<16;c++) if (c & trueLiterals) satisfied |= 1 << c
    for (let f=0;f<states;f++) if ((f & ~satisfied) === 0) counts[f]++
  }
  return counts
}

// For each valuation evaluate the nested gate at all 65536 formulas
// by removing the first clause, then adding it back with imax.
// No consistency or Boolean-valued restriction on the four slots.
function levels(bound,hit) {
  const seen=new Uint8Array(states)
  const clause=new Uint8Array(16), gate=new Uint8Array(states)
  for (let n=0;n<(bound+1)**5;n++) {
    let k=n
    function next() {
      const v=k%(bound+1)
      k=Math.floor(k/(bound+1))
      return v
    }
    const t=next(), slots=[next(),next(),next(),next()]
    const [p,q,r,s]=slots
    const input=Math.max(p,q,r,s,imax(imax(t,p),q),imax(imax(t,r),s))
    for (let c=1;c<16;c++)
      clause[c]=Math.max(slots[lowBitIndex(c)],clause[c&(c-1)])
    gate[0]=t
    for (let f=1;f<states;f++)
      gate[f]=imax(gate[f&(f-1)],clause[lowBitIndex(f)])
    for (let f=0;f<states;f++) if (hit(input,Math.max(1,gate[f]))) seen[f]=1
  }
  return seen
}

const models=truthTable()
const first=levels(1,(i,j)=>i===0 && j>0)
const second=levels(2,(i,j)=>i<=1 && j>1)
const escape=levels(3,(i,j)=>j>i+1)
const byModels=[0,0,0,0,0]
for (let f=0;f<states;f++) {
  const sat=Number(models[f]>0)
  assert.equal(first[f],1)
  assert.equal(second[f],sat)
  assert.equal(escape[f],sat)
  byModels[models[f]]++
}
const totals={formulas:states,byModels,valuations:2**5+3**5+4**5,
  evaluations:states*(2**5+3**5+4**5)}
if (process.argv.includes('--check')) {
  assert.deepEqual(totals, {formulas:65536,byModels:[53376,8704,2816,512,128],
    valuations:1299,evaluations:85131264})
  console.log('All 65536 two-variable clause sets agreed on rank two, escape and satisfiability.')
} else {
  console.log(totals)
}
