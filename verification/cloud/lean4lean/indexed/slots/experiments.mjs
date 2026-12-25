// Finite arithmetic experiments only. No checker, admission or proof replay.
// Prices grow strictly along dependencies. Enumerate small circuits by
// adding distinct prices in increasing order, ignoring repeated gates.
import assert from 'node:assert/strict'

const cap = 12
const first = new Map()
let states = 0
function search(prices, cost) {
  ++states
  const last = prices.at(-1)
  if (!first.has(last) || first.get(last) > cost) first.set(last,cost)
  // Repetitions allowed. Enumerate all affordable multisets of inputs.
  // Paying for more inputs to get the same next price is dominated.
  const options = new Map()
  function choose(start, price, bill) {
    if (price > last) {
      if (!options.has(price) || options.get(price)>bill) options.set(price,bill)
    }
    if (bill === cap) return
    for (let i=start; i<prices.length; ++i) choose(i,price+prices[i],bill+1)
  }
  choose(0,1,cost)
  for (const [price,bill] of options) search([...prices,price],bill)
}

// Independent maximum over all last fan-ins, with free identity rows.
const peak = [1n]
for (let c=1; c<=120; ++c) {
  const choices = peak.map((n,i)=>1n+BigInt(c-i)*n)
  const best = choices.reduce((a,b)=>a>b?a:b)
  if (c>=8) {
    assert.equal(best,choices[c-3])
    assert.equal(choices.filter(x=>x===best).length,1)
  }
  peak.push(best)
}
search([1],0)
let gap
for (let c=0; c<=cap; ++c) {
  const possible = [...first].filter(([,cost])=>cost<=c).map(([d])=>d)
  assert.equal(BigInt(Math.max(...possible)),peak[c])
  for (let d=1; d<=Number(peak[c]); ++d)
    if (!possible.includes(d)) gap ??= {c,d,maximum:Number(peak[c])}
}
assert.equal(peak.findIndex(n=>n>=100000n),30)
assert.equal(peak.findIndex(n=>n>=1000000n),37)

// Search for cheap exact witnesses, restricting each new gate to k copies
// of the preceding output plus q copies of the unit. No global optimality.
const memo = new Map([[1,{cost:0,rows:[[]]}]])
function chain(d) {
  if (memo.has(d)) return memo.get(d)
  let best
  for (let k=1; k<=Math.min(6,d-1); ++k) {
    for (let q=(d-1)%k; q<=Math.min(4,d-1-k); q+=k) {
      if (k===1 && d>20) continue
      const {cost,rows} = chain((d-1-q)/k)
      if (!best || best.cost>cost+k+q)
        best = {cost:cost+k+q,rows:[...rows,[...Array(k).fill(rows.length-1),...Array(q).fill(0)]]}
    }
  }
  assert.ok(best)
  memo.set(d,best)
  return best
}
const {rows} = chain(99999)
const i = rows.length-1
// 1+3*100000+2*99999=499999, then double and increment.
rows.push([i],[i+1,i+1,i+1,i,i],[i+2,i+2],[i+3])
const outputs = []
for (const w of rows) {
  assert.ok(w.every(j=>j>=0 && j<outputs.length))
  outputs.push(w.reduce((n,j)=>n+outputs[j],1))
}
assert.deepEqual(outputs.slice(-5),[99999,100000,499999,999999,1000000])
console.log({cap,states,gap,thresholds:[29,30,36,37].map(c=>peak[c]),
             jointCalls:rows.flat().length,outputs})
console.log(JSON.stringify(rows))
