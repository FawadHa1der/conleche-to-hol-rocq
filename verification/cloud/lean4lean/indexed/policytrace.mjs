// Independent experiment. Compare a lambda evaluator to a shortcut that
// follows the word up to its first eraser, stuck head or failing lookup.
// --emit writes closed examples against LeanPort itself.
import assert from 'node:assert/strict';

const names = { I:11, K:12, T:13, E:14, O:15, P:16, A:17, X:18, Y:19, Z:20 };
const app = (h,x) => [h,x], lam = (a,b) => ({a,b}), id = a => lam(a,0);
const isApp = Array.isArray, isLam = t => typeof t === 'object' && !isApp(t);
const isConst = t => typeof t === 'string' && t !== '#';
const ready = id('B'), drop = lam('C',ready);
const env = {
  I:['definition',id('C')], K:['definition',drop],
  T:['theorem',id('C')], E:['theorem',drop],
  O:['opaque',id('C')], P:['opaque',drop], A:['assumption'],
  N:['definition',id('C')], R:['opaque',drop],
  X:['definition',ready], Y:['theorem',app('T','X')]
};
const form = (w,t) => [...w].reduceRight((x,h) => app(h,x),t);
const empty = 'Decline OutOfFuel', unsupported = 'Decline UnsupportedExpression';
const unknown = 'Reject UnknownConstant', arity = 'Reject UniverseArity';

function walk(t,visit,k) {
  if (typeof t === 'number') return visit(t,k);
  if (isApp(t)) return app(walk(t[0],visit,k),walk(t[1],visit,k));
  if (isLam(t)) return lam(t.a,walk(t.b,visit,k+1));
  return t; // all lambda annotations are closed
}
function beta(body,x) {
  return walk(body,(n,k) => n < k ? n : n > k ? n-1 :
    k === 0 ? x : walk(x,(m,j) => m<j ? m : m+k,0),0);
}
function execute(w,s,f,cap,guard) {
  if (!f) return empty;
  if (guard && s.x === '#') return unsupported;
  let t = form(w,s.x);
  while (cap-- > 0) {
    let depth = f;
    for (;;) {
      if (!depth--) return empty;
      let h = t;
      const args = [];
      while (isApp(h)) { args.push(h[1]); h = h[0]; }
      if (args.length && !depth) return empty;
      if (isLam(h) && args.length) {
        // Only contract the original syntactic block of lambdas here.
        let l = h;
        do { h = beta(h.b,args.pop()); l = l.b; } while (args.length && isLam(l));
        t = args.reduceRight(app,h);
        continue;
      }
      if (!isConst(h)) return t;
      if (h === 'U') return arity;
      if (!env[h]) return unknown;
      if ((h === 'N' || h === 'R') && args.length === 1 && isConst(args[0]))
        return unsupported;
      const [kind,v] = env[h];
      if (kind === 'opaque' || kind === 'assumption') return t;
      t = args.reduceRight(app,v);
      break;
    }
  }
  return empty;
}

const seed = (x,need,value,rounds=1) => ({x,need,value,rounds});
const delta = lam('B',app(0,0)), omega = app(delta,delta);
const seeds = {
  omega:seed(omega,Infinity,null),
  buried:seed(lam('C',omega),1,lam('C',omega)),
  open:seed(0,1,0), stable:seed(ready,1,ready),
  neutral:seed(app(1,omega),2,app(1,omega)),
  capture:seed(app(lam('B',lam('C',1)),0),2,lam('C',1)),
  batch:seed(app(app(lam('B',lam('C',app(1,0))),id('C')),1),3,1),
  delayed:seed(app(app(id('C'),id('T')),ready),3,ready),
  named:seed('X',1,ready,2), linked:seed('Y',2,ready,4),
  missing:seed('Z',1,unknown), arity:seed('U',1,arity), literal:seed('#',1,'#')
};

// This calculation uses static seed costs and never reduces a term.
function predict(w,s,f,cap,guard) {
  if (!f) return empty;
  if (guard && s.x === '#') return unsupported;
  for (let i=0; i<w.length; i++) {
    if (i>=cap || f<(i===0 ? 2 : 3)) return empty;
    const h = w[i];
    if ((h === 'N' || h === 'R') && i === w.length-1 && isConst(s.x)) return unsupported;
    if (h === 'Z') return unknown;
    if ('OPAR'.includes(h)) return form(w.slice(i),s.x);
    if (h === 'K' || h === 'E') return i+1<cap ? ready : empty;
    assert.ok('ITN'.includes(h));
  }
  if (w.length+s.rounds>cap) return empty;
  if (s.x === 'Y') return f<2 ? empty : ready;
  if (f-Number(Boolean(w.length))<s.need) return empty;
  return s.value;
}

const normal = 100000, eager = 1000000;
const range = n => Array.from({length:n},(_,i)=>i);
const params = [
  ...[ [normal,true], [normal,false], [eager,false] ]
    .flatMap(([r,g]) => range(6).map(f => [f,r,g])),
  ...range(6).map(r => [7,r,false])
];

const header = `From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
Import ListNotations.
Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition C := EPi NameAnon BDefault B B.
Definition T := EPi NameAnon BDefault C C.
Definition ident := ELam NameAnon BDefault B (EBVar 0).
Definition iid := ELam NameAnon BDefault C (EBVar 0).
Definition drop := ELam NameAnon BDefault C ident.
Definition key := NameNum NameAnon.
Definition decl n v := InputDefinition HintOpaque n [] T v InputSafe.
Definition inputs :=
  [decl (key 11%N) iid;
   decl (key 12%N) drop;
   InputTheorem (key 13%N) [] T iid;
   InputTheorem (key 14%N) [] T drop;
   InputOpaque (key 15%N) [] T iid false;
   InputOpaque (key 16%N) [] T drop false;
   InputAxiom (key 17%N) [] T false;
   decl core_reduce_nat_name iid;
   InputOpaque core_reduce_bool_name [] T drop false;
   InputDefinition HintOpaque (key 18%N) [] C ident InputSafe;
   InputTheorem (key 19%N) [] C (EApp (EConst (key 13%N) []) (EConst (key 18%N) []))].
Definition history := check_declarations 32 [] inputs.
Definition g := push_binding (push_binding empty_context C None) B None.
Definition compose (ns:list name) t :=
  fold_right (fun n x=>EApp (EConst n []) x) t ns.
Definition run t :=
  match history with
  | Accept e =>
    map (fun f=>whnf f e [] g t) (seq 0 6) ++
    map (fun f=>whnf_method (checker_mode NormalReduction f e []) g t) (seq 0 6) ++
    map (fun f=>whnf_method (checker_mode EagerReduction f e []) g t) (seq 0 6) ++
    map (fun r=>whnf_loop r (checker_mode NormalReduction 6 e []) 6 e [] g t) (seq 0 6)
  | _=>[] end.
Example admission : match history with Accept e=>length e | _=>0 end = 11.
Proof. vm_compute. reflexivity. Qed.`;

const key = h => h === 'N' ? 'core_reduce_nat_name' :
                 h === 'R' ? 'core_reduce_bool_name' : '(key '+names[h]+'%N)';
function expr(t) {
  if (isApp(t)) return '(EApp '+expr(t[0])+' '+expr(t[1])+')';
  if (isLam(t)) return '(ELam NameAnon BDefault '+t.a+' '+expr(t.b)+')';
  if (typeof t === 'number') return '(EBVar '+t+')';
  if (t === '#') return '(ELit (LitNat 0%N))';
  if (t === 'U') return '(EConst (key 18%N) [LZero])';
  return '(EConst '+key(t)+' [])';
}
const answer = t => typeof t === 'string' && t.includes(' ') ? t : 'Accept '+expr(t);
const emit = process.argv.includes('--emit');
const stats = {words:0,rows:0,examples:0,emittedRows:0,long:0};
if (emit) console.log(header);
const examples = {
  omega:['K','E','O','P','A','ITET','TOR','RK','IITK','IIIITK','NI','IEZ','RA'],
  linked:['','I','K','N','R','O','ITN','ITR','TRT'],
  named:['','T','E','N','R','NN','RR','NK','RI','KNR','ITTT'],
  missing:['','Z','IZ','KZ','PZ','I','E','A','N','R','NI','ITTZ'],
  arity:['','I','O','E','N','R'],
  literal:['','T','K','A','R','N','Z','INZ'],
  stable:['','N','R','T','K','IA','IO','IP','ITIT','TTITI','NR'],
  open:['N','R','TI','TIE','OP'],
  neutral:['I','R','T','E','P'],
  buried:['K','I','IT','N'],
  capture:['','I','E','T','R','A'],
  batch:['','IK','N','T','O','A'],
  delayed:['','T','ITN','ITR','E','IK','O']
};
for (const [label,ws] of Object.entries(examples)) {
  const s = seeds[label];
  for (const w of ws) {
    const rows = params.map(p => {
      const v = predict(w,s,...p);
      assert.deepEqual(execute(w,s,...p),v,[w,label,...p].join('/'));
      return answer(v);
    });
    if (emit) {
      console.log('Example test_'+label+'_'+w+' : run (compose ['+[...w].map(key).join(';')+'] '+expr(s.x)+') =');
      console.log('  ['+rows.join(';\n   ')+'].\nProof. vm_compute. reflexivity. Qed.');
    }
    stats.examples++;
    stats.emittedRows+=rows.length;
  }
}

function* words(n,w='') {
  yield w;
  if (n) for (const h of 'IKTEOPANRZ') yield* words(n-1,w+h);
}

if (!emit) {
  for (const w of words(3)) {
    stats.words++;
    for (const [label,s] of Object.entries(seeds)) {
      for (const p of params) {
        assert.deepEqual(execute(w,s,...p),predict(w,s,...p),[w,label,...p].join('/'));
        stats.rows++;
      }
    }
  }
  // JS only. A final eraser needs one more round than an opaque
  // operator at the same position. A final native guard may also stop.
  for (const cap of [normal,eager]) {
    const prefix = 'I'.repeat(cap-1);
    for (const [w,s,value] of [
      [prefix+'K',seeds.omega,empty],
      [prefix+'P',seeds.omega,app('P',omega)],
      [prefix+'N',seeds.named,unsupported],
      [prefix+'IN',seeds.named,empty],
      [prefix.slice(1)+'E',seeds.omega,ready],
    ]) {
      assert.deepEqual(predict(w,s,4,cap,false),value);
      assert.deepEqual(execute(w,s,4,cap,false),value);
      stats.long++;
    }
  }
  if (process.argv.includes('--check')) assert.deepEqual(stats,{
    words:1111,rows:346632,examples:103,emittedRows:2472,long:10
  });
  console.log(stats);
}
