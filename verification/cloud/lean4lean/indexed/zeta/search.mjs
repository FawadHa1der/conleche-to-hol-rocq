// Independent finite searches. Run with node zeta/search.mjs from indexed.
// These operate on integers. The Rocq proofs check the concrete witnesses,
// and derive bounds without trusting the search, pruning or state counts.
import assert from 'node:assert/strict'

// Enumerate multisets of previous registers, one complete row at a time.
// Share repeated prices and visit the remaining positive prices in order.
// This differs from Enumerate.v's incremental word construction.
function attainable(budget) {
  const banks = []
  function grow(bank, left) {
    banks.push(bank)
    const next = new Map()
    function choose(first, sum, k) {
      if (sum>bank.at(-1) && !(next.get(sum)<=k)) next.set(sum,k)
      if (k===left) return
      for (let j=first; j<bank.length; ++j) choose(j,sum+bank[j],k+1)
    }
    choose(0,1,0)
    for (const [price,n] of next) grow([...bank,price],left-n)
  }
  grow([1],budget)
  return banks
}

const small = Array.from({length:8},(_,i)=>attainable(i))
function covers(c,...prices) {
  return small[c].some(bank=>prices.every(p=>bank.includes(p)))
}
assert.ok(covers(3,3) && covers(3,5) && !covers(3,3,5) && covers(4,3,5))
assert.ok(!covers(6,14) && covers(7,14))
for (const [c,banks] of small.entries()) {
  const prices = [...new Set(banks.flat())].sort((a,b)=>a-b)
  console.log({budget:c,states:banks.length,prices})
}

// Upper bound after c more references and r more paid rows, starting
// from maximum price x. Repeating x k times yields k*x+1. A composition
// of such operations is affine in x. Drop dominated pairs of coefficients.
function bounds(cost,rows,width) {
  const dp = Array.from({length:cost+1},()=>Array.from({length:rows+1},()=>[[1,0]]))
  for (let c=1;c<=cost;++c) for (let r=1;r<=rows;++r) {
    const options = dp[c][r]
    for (let k=1;k<=Math.min(c,width);++k)
      for (const [a,b] of dp[c-k][r-1]) options.push([k*a,a+b])
    options.sort(([a,b],[u,v])=>u-a||v-b)
    let best = -1
    dp[c][r] = options.filter(([,b])=>{
      if (b<=best) return false
      best = b
      return true
    })
  }
  return (c,r,x)=>Math.max(...dp[c][r].map(([a,b])=>a*x+b))
}

// Test the prefix producing 99999. Each branch visits distinct prices
// in increasing order. Within a gate the indices are nonincreasing.
// One representative suffices for equal outputs at a fixed word length.
function find(width,rows) {
  const cost = 31, target = 99999
  const max = bounds(cost,rows-1,width)
  const seenByDepth = Array(rows).fill(0)
  function grow(bank,words,c,r) {
    ++seenByDepth[words.length-1]
    const previous = bank.at(-1)
    if (previous===target) return words
    if (!c || !r || max(c,r,previous)<target) return
    for (let k=1; k<=Math.min(c,width); ++k) {
      const results = new Set()
      function choose(last,total,word) {
        const left = k-word.length
        if (total>target) return
        if (!left) {
          if (total<=previous || results.has(total)) return
          results.add(total)
          return grow([...bank,total],[...words,word],c-k,r-1)
        }
        for (let i=last; i>=0; --i) {
          if (max(c-k,r-1,total+left*bank[i])<target) break
          const hit = choose(i,total+bank[i],[...word,i])
          if (hit) return hit
        }
      }
      const hit = choose(bank.length-1,1,[])
      if (hit) return hit
    }
  }
  const found = grow([1],[[]],cost,rows-1)
  const count = seenByDepth.reduce((a,b)=>a+b)
  console.log({width,rows,ceiling:max(cost,rows-1,1),found:!!found,count,seenByDepth})
  return found
}

function validate(words,width) {
  const i=words.length-1
  words.push([i])
  if (width<5) words.push([i,i],[i+2,i+2,i+1],[i+3,i+3],[i+4])
  else words.push([i+1,i+1,i+1,i,i],[i+2,i+2],[i+3])
  const prices = []
  for (const w of words) {
    assert.ok(w.length<=width)
    assert.ok(w.every(j=>0<=j && j<prices.length))
    prices.push(w.reduce((s,j)=>s+prices[j],1))
  }
  assert.equal(words.flat().length,40)
  for (const d of [99999,100000,999999,1000000]) assert.ok(prices.includes(d))
  console.log(JSON.stringify({rows:words.length,words,prices}))
}

for (const [width,prefix] of [[31,12],[5,12],[4,13],[3,15]]) {
  assert.equal(find(width,prefix-1),undefined)
  validate(find(width,prefix),width)
}
