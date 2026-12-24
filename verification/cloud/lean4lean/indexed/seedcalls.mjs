// Finite named-call controls. Run with --check or redirect --emit to SeedCases.v.
// The dynamic evaluator uses raw expressions and beta substitution. The second
// computes one static (depth, rounds, outcome) profile from declaration recipes.
import assert from 'node:assert/strict'

const app=(f,x)=>[f,x], lam=(a,b)=>({a,b})
const apply=(word,tail)=>Array.from(word).reduceRight((v,f)=>app(f,v),tail)
const isApp=Array.isArray
const named=v=>typeof v==='string'
const isLam=v=>v!==null && typeof v==='object' && !isApp(v)
const ident=lam('B',0), pass=lam('C',0), dup=lam('B',app(0,0))
const local=[ident,app(pass,ident),app(pass,app(pass,ident)),app(dup,dup)]
const out='OutOfFuel', blocked='UnsupportedExpression'
const normal=100000, eager=1000000

// Types B = forall P : Prop, P, C = B -> B, T = C -> C.
// The order is intentional. Every stored reference points backwards.
// For an operator, null means pass, erase(u) returns the closed u,
// and a single name is a direct operator alias. A seed stores an expression.
// Operators b,c,d,e and alias f erase to stored non-local expressions.
// They probe a generalization beyond the closed local erasers in SeedGraph.
const erase=body=>({body})
const declarations=[
  ['I','def','T',null], ['K','def','T',erase(0)], ['T','thm','T',null],
  ['O','opaque','T',null], ['A','axiom','T'],
  ['N','def','T',null], ['R','opaque','T',erase(0)],
  ['F','def','T','N'], ['G','thm','T','F'], ['H','def','T','R'],
  ['X','def','C',0], ['Y','def','C','X'], ['Z','thm','C','Y'],
  ['W','opaque','C',0], ['U','axiom','C'], ['V','def','C','W'],
  ['L','def','C',2], ['B','def','C',apply('NI','Z')],
  ['J','thm','C',apply('IN','Z')], ['Q','def','C','J'],
  ['S','def','C',apply('G','X')], ['P','def','C',apply('K','S')],
  ['E','thm','C',apply('O','S')], ['D','opaque','C',apply('N','S')],
  ['M','def','C',apply('H','X')], ['C','def','C',apply('N',1)],
  ['a','def','T',erase(2)], ['b','def','T',erase('Q')],
  ['c','def','T',erase(app('T','Z'))], ['d','thm','T',erase(app('N','X'))],
  ['e','def','T',erase(app('N',1))], ['f','def','T','c'],
  ['g','def','C',apply('fI','X')], ['h','thm','C',apply('c','S')]
]
const env=new Map()
function raw(x) {
  if (isApp(x)) return app(x[0],raw(x[1]))
  if (named(x)) return x
  return local[x]
}
for (const [n,style,ty,recipe] of declarations) {
  const open=style==='def'||style==='thm'
  const value=recipe===undefined ? undefined : ty==='C' ? raw(recipe)
              : recipe===null ? pass : named(recipe) ? recipe : lam('C',raw(recipe.body))
  function validate(t,k) {
    if (isApp(t)) { validate(t[0],k); validate(t[1],k) }
    else if (isLam(t)) validate(t.b,k+1)
    else if (named(t)) assert.ok(env.has(t))
    else assert.ok(t<k)
  }
  if (value!==undefined) validate(value,0)
  assert.ok(!env.has(n))
  env.set(n,{style,ty,recipe,open,value})
}

// All arguments are closed and all applications are unary. Only the original
// syntactic lambda is available to the core before processing the next call.
function substitute(t,x,k=0) {
  if (isApp(t)) return app(substitute(t[0],x,k),substitute(t[1],x,k))
  if (isLam(t)) return lam(t.a,substitute(t.b,x,k+1))
  if (named(t)) return t
  return t===k ? x : t>k ? t-1 : t
}
function execute(t,fuel,rounds) {
  while (rounds-->0) {
    let d=fuel
    while (isApp(t) && isLam(t[0])) {
      if (d<2) return out
      t=substitute(t[0].b,t[1])
      --d
    }
    if (!d) return out
    if (isLam(t)) return t
    const head=isApp(t) ? t[0] : t
    const decl=env.get(head)
    if (isApp(t)) {
      if (d<2) return out
      if (named(t[1]) && (head==='N'||head==='R')) return blocked
    }
    if (!decl.open) return t
    t=isApp(t) ? app(decl.value,t[1]) : decl.value
  }
  return out
}

// Pending beta costs one extra depth unit on the current round alone.
// A delta step through an alias does not inherit that debt.
function profile(x) {
  let fuel=0, rounds=0, pending=0
  for (;;) {
    ++rounds
    if (typeof x==='number') {
      return {fuel:Math.max(fuel,pending+[1,2,3,Infinity][x]),rounds,value:ident}
    }
    fuel=Math.max(fuel,pending+(named(x) ? 1 : 2))
    if (named(x)) {
      const seed=env.get(x)
      if (!seed.open) return {fuel,rounds,value:x}
      x=seed.recipe
      pending=0
      continue
    }
    const [op,arg]=x, {open,recipe}=env.get(op)
    if ((op==='N'||op==='R') && named(arg)) return {fuel,rounds,value:blocked}
    if (!open) return {fuel,rounds,value:raw(x)}
    if (named(recipe)) { x=app(recipe,arg); pending=0 }
    else { x=recipe===null ? arg : recipe.body; pending=1 }
  }
}
const predict=(p,fuel,rounds)=>fuel<p.fuel || rounds<p.rounds ? out : p.value
const range=n=>Array.from({length:n},(_,i)=>i)
const ops=declarations.filter(d=>d[2]==='T').map(d=>d[0])
const seeds=declarations.filter(d=>d[2]==='C').map(d=>d[0])
const examples=[
  ...seeds.map(x=>['',x]),
  ...['I','IT','O','A','K','N','R','F','G','H','FN','NF','IN','NI','TIN',
    'IF','IH','IG','IKN','KNR','RIN','RN','IIH','OIG','aN','b','c','d','e','f'].map(w=>[w,'X']),
  ...['N','G','H','I','K','O','NA'].map(w=>[w,'W']),
  ...['N','R','NI','IN','K','O','I','G','NG','GN'].map(w=>[w,1]),
  ['I',2], ['I','U'], ['N','U'], ['R','V'], ['N','D'], ['I','L'], ['II','L'],
  ['I','Z'], ['I','Q'], ['IT','B'], ['O','J'], ['K','M'], ['O','h'],
  ['I','E'], ['GI','S'], ['bG','S'], ['cG','Q'], ['N','g'], ['f','J'],
  ['K',3], ['a',3], ['b',3], ['d',3], ['I',3], ['O',3], ['N',3]
]
const key=n=>n==='N' ? 'core_reduce_nat_name' : n==='R' ? 'core_reduce_bool_name' :
  '(key '+(n.charCodeAt(0)+100)+'%N)'
function expr(x) {
  if (isApp(x)) return '(EApp '+expr(x[0])+' '+expr(x[1])+')'
  if (isLam(x)) return '(ELam NameAnon BDefault '+x.a+' '+expr(x.b)+')'
  if (named(x)) return '(EConst '+key(x)+' [])'
  return '(EBVar '+x+')'
}
function decl([n,style,ty]) {
  const lhs=key(n)+' [] '+ty
  if (style==='axiom') return 'InputAxiom '+lhs+' false'
  const body=expr(env.get(n).value)
  if (style==='opaque') return 'InputOpaque '+lhs+' '+body+' false'
  if (style==='thm') return 'InputTheorem '+lhs+' '+body
  return 'InputDefinition HintOpaque '+lhs+' '+body+' InputSafe'
}
const render=v=>v===out||v===blocked ? 'Decline '+v : 'Accept '+expr(v)
const header=`From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
Import ListNotations.
Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition C := EPi NameAnon BDefault B B.
Definition T := EPi NameAnon BDefault C C.
Definition key := NameNum NameAnon.
Definition inputs :=
  [${declarations.map(decl).join(';\n   ')}].
Definition history := check_declarations 32 [] inputs.
Definition table := match history with Accept e=>e | _=>[] end.
Example admission : length table=${env.size}.
Proof. vm_compute. reflexivity. Qed.

Definition alias n m := InputDefinition HintOpaque n [] C (EConst m []) InputSafe.
Example self : check_declarations 32 [] [alias (key 1%N) (key 1%N)]=Reject UnknownConstant.
Proof. vm_compute. reflexivity. Qed.
Example forward : check_declarations 32 [] [alias (key 1%N) (key 2%N);
  InputDefinition HintOpaque (key 2%N) [] C ${expr(ident)} InputSafe]=Reject UnknownConstant.
Proof. vm_compute. reflexivity. Qed.
Example duplicate : check_declarations 32 table
  [alias ${key('X')} ${key('X')}]=Reject DuplicateDeclaration.
Proof. vm_compute. reflexivity. Qed.

Definition run env t r :=
  let g:=empty_context in
  let loop f n := whnf_loop n (checker_mode NormalReduction f env []) f env [] g t in
  map (fun f=>whnf f env [] g t) (seq 0 6) ++
  map (fun f=>whnf_method (checker_mode NormalReduction f env []) g t) (seq 0 6) ++
  map (fun f=>whnf_method (checker_mode EagerReduction f env []) g t) (seq 0 6) ++
  map (fun f=>loop f r) (seq 0 5) ++
  [loop 5 (Nat.pred r); loop 5 r; loop 5 (S r)].
Definition compare env t :=
  [check 32 env [] empty_context t C;
   check_defeq 32 env [] empty_context t ${expr(ident)}].`
const stats={declarations:env.size,examples:0,emitted:0,typed:0,terms:0,rows:0,long:0}
const emit=process.argv.includes('--emit')
function test(x,p,f,c) {
  const y=predict(p,f,c)
  assert.deepEqual(execute(raw(x),f,c),y,JSON.stringify([x,f,c]))
  return y
}
if (emit) console.log(header)
for (const [word,s] of examples) {
  const x=apply(word,s), p=profile(x), r=p.rounds
  const rows=[...[normal,normal,eager].flatMap(c=>range(6).map(f=>test(x,p,f,c))),
    ...range(5).map(f=>test(x,p,f+1,r)), ...[r-1,r,r+1].map(n=>test(x,p,6,n))]
  ++stats.examples
  stats.emitted+=rows.length
  if (s!==3) ++stats.typed
  if (emit) {
    const tag=(word||'bare')+'_'+s
    console.log('Example run_'+tag+' : run table '+expr(raw(x))+' '+r+' =')
    console.log('  ['+rows.map(render).join(';\n   ')+'].\nProof. vm_compute. reflexivity. Qed.')
    if (s!==3) console.log('Example checked_'+tag+' : compare table '+expr(raw(x))+
      '=[Accept tt; Accept tt].\nProof. vm_compute. reflexivity. Qed.')
  }
}

function* words(n,prefix='') {
  yield prefix
  if (n) for (const x of ops) yield* words(n-1,prefix+x)
}
if (!emit) {
  for (const word of words(3)) for (const s of [...seeds,0,1,2,3]) {
    const x=apply(word,s), p=profile(x)
    for (const c of [p.rounds-1,p.rounds,p.rounds+1,normal,eager]) for (let f=0;f<=5;f++) {
      test(x,p,f,c)
      ++stats.rows
    }
    ++stats.terms
  }
  // Only the static predictor visits the million-frame boundary.
  for (const cap of [normal,eager]) for (const x of ['X','Q','Z','W','J','B','S']) {
    const p=profile(x)
    let v=x
    for (let i=p.rounds;i<cap;++i) v=app('I',v)
    assert.equal(predict(profile(v),4,cap),p.value)
    assert.equal(predict(profile(app('I',v)),4,cap),out)
    stats.long+=2
  }
  if (process.argv.includes('--check')) {
    assert.deepEqual(stats,{
      declarations:34,examples:91,emitted:2366,typed:84,terms:96118,rows:2883540,long:28
    })
    // Reordering two identity heads toggles native reduction.
    assert.deepEqual(profile(apply('IN','X')),{fuel:3,rounds:2,value:blocked})
    assert.deepEqual(profile(apply('NI','X')),{fuel:3,rounds:4,value:ident})
    // G aliases F which aliases N. Neither alias triggers the hook itself.
    assert.deepEqual(profile(app('G','X')),{fuel:2,rounds:3,value:blocked})
    // L stores exactly local[2]. Naming it trades a round for one depth unit.
    assert.deepEqual(profile(app('I','L')),{fuel:3,rounds:3,value:ident})
    assert.deepEqual(profile(app('I',2)),{fuel:4,rounds:2,value:ident})
    // An earlier opaque head keeps the bad inner term unexamined.
    assert.deepEqual(profile(app('O','J')),{fuel:2,rounds:1,value:app('O','J')})
  }
  console.log(stats)
}
