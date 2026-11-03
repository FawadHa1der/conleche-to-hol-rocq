(** Complete forward bounds-check analysis at the pinned ConAgua revision.
    Analysis bounds use Rocq's binary naturals N, preserving Lean Nat's
    nonnegative arithmetic and truncated subtraction without unary 2^64.
    This module contains the computation; its soundness is proved separately. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin.
Set Implicit Arguments.
Module AguaLBce.
Inductive akey := KB : nat -> akey | KW : AguaL.tiered -> akey | KT : nat -> AguaL.expr -> akey
  | KH : AguaL.tiered -> akey | KU : nat -> AguaL.expr -> akey.
Fixpoint pure e := match e with
  | AguaL.Const _ | AguaL.Var _=>true | AguaL.Binary _ a b=>pure a && pure b | _=>false end.
Definition bin_eq_dec (a b : binop) : {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition binEq a b := if bin_eq_dec a b then true else false.
Fixpoint beqP a b := match a,b with
  | AguaL.Const x,AguaL.Const y=>eqb x y | AguaL.Var x,AguaL.Var y=>Nat.eqb x y
  | AguaL.Binary op a b,AguaL.Binary op' a' b'=>binEq op op' && beqP a a' && beqP b b'
  | _,_=>false end.
Fixpoint readsV y e := match e with
  | AguaL.Var x=>Nat.eqb x y
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>readsV y a || readsV y b
  | AguaL.Ld8 _ i | AguaL.Ld64 _ i | AguaL.Ldc _ i | AguaL.Ld8x8 _ i=>readsV y i
  | AguaL.Ld64T _ t i | AguaL.Ld32T _ t i | AguaL.Ld32H _ t i _=>readsV y t || readsV y i
  | AguaL.Len64T _ t=>readsV y t | _=>false end.
Definition keyPure k := match k with KT _ t|KU _ t=>pure t|_=>true end.
Definition keyReadsV x k := match k with KT _ t|KU _ t=>readsV x t|_=>false end.
Definition keyEq k k' := match k,k' with
  | KB a,KB b=>Nat.eqb a b | KW a,KW b | KH a,KH b=>AguaL.tierEq a b
  | KT a t,KT b u | KU a t,KU b u=>Nat.eqb a b && beqP t u | _,_=>false end.
Definition keyT a t := match t with
  | AguaL.Const c=>Some (KW (AguaL.tierA a c))
  | _=>if pure t then Some (KT a t) else None end.
Definition key32 a t := match t with
  | AguaL.Const c=>Some (KH (AguaL.tierA a c))
  | _=>if pure t then Some (KU a t) else None end.
Record facts := Facts { lt : list (akey*AguaL.expr); hi : list (nat*N) }.
Definition empty := Facts [] [].
Definition unsignedN w := Z.to_N (U w).
Definition modulusN := (2^64)%N.
Fixpoint hiLookup x (xs : list (nat*N)) := match xs with
  | []=>None | (y,n)::ys=>if Nat.eqb x y then Some n else hiLookup x ys end.
Fixpoint hiE bounds e : option N := match e with
  | AguaL.Const k=>Some (N.succ (unsignedN k))
  | AguaL.Var x=>hiLookup x bounds
  | AguaL.Binary BAnd a b=>match hiE bounds a with
      | Some x=>Some (match hiE bounds b with Some y=>N.min x y|None=>x end)
      | None=>hiE bounds b end
  | AguaL.Binary BShr a (AguaL.Const s)=>Some (N.succ
      (N.shiftr (N.pred (match hiE bounds a with Some n=>n|None=>modulusN end)) (unsignedN s mod 64)%N))
  | AguaL.Binary BAdd a b=>match hiE bounds a,hiE bounds b with
      | Some x,Some y=>if N.leb (x+y-1) modulusN then Some (x+y-1)%N else None
      | _,_=>None end
  | _=>None end.
Definition lenKey e := match e with
  | AguaL.Len8 a=>Some (KB a) | AguaL.Len64 a=>Some (KW (AguaL.tier0 a))
  | AguaL.Len64T a t=>keyT a t | _=>None end.
Definition optLoad (k : option akey) (i : AguaL.expr) := match k with Some k=>[(k,i)]|None=>[] end.
Fixpoint loads e := match e with
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>loads a++loads b
  | AguaL.Ld8 a i=>(KB a,i)::loads i | AguaL.Ld64 a i=>(KW (AguaL.tier0 a),i)::loads i
  | AguaL.Ld64T a t i | AguaL.Ld32H a t i _=>optLoad (keyT a t) i++loads t++loads i
  | AguaL.Ld32T a t i=>optLoad (key32 a t) i++loads t++loads i
  | AguaL.Ldc _ i | AguaL.Ld8x8 _ i=>loads i | AguaL.Len64T _ t=>loads t | _=>[] end.
Fixpoint loadsAny c := match c with
  | AguaL.Compare _ a b=>loads a++loads b
  | AguaL.CAnd p _ | AguaL.COr p _ | AguaL.CNot p=>loadsAny p end.
Fixpoint loadsC c (pol : bool) := match c with
  | AguaL.Compare _ a b=>loads a++loads b
  | AguaL.CAnd p q=>if pol then loadsC p true++loadsC q true else loadsAny p
  | AguaL.COr p q=>if pol then loadsAny p else loadsC p false++loadsC q false
  | AguaL.CNot p=>loadsC p (negb pol) end.
Definition maxLt := 48%nat.
Definition addLt fa k e := if pure e && keyPure k &&
  negb (existsb (fun f=>keyEq (fst f) k && beqP (snd f) e) (lt fa))
  then Facts (firstn maxLt ((k,e)::lt fa)) (hi fa) else fa.
Fixpoint addLoads fa xs := match xs with []=>fa|(k,e)::xs=>addLoads (addLt fa k e) xs end.
Definition kill fa x := Facts
  (filter (fun f=>negb (keyReadsV x (fst f)) && negb (readsV x (snd f))) (lt fa))
  (filter (fun f=>negb (Nat.eqb (fst f) x)) (hi fa)).
Fixpoint killAll fa xs := match xs with []=>fa|x::xs=>killAll (kill fa x) xs end.
Definition cmpF fa op a b pol := match op,pol with
  | AguaL.Ult,true=>match lenKey b with Some k=>addLt fa k a|None=>fa end
  | AguaL.Ule,false=>match lenKey a with Some k=>addLt fa k b|None=>fa end
  | _,_=>fa end.
Fixpoint condF fa c pol := match c with
  | AguaL.Compare op a b=>cmpF fa op a b pol
  | AguaL.CAnd p q=>if pol then condF (condF fa p true) q true else fa
  | AguaL.COr p q=>if pol then fa else condF (condF fa p false) q false
  | AguaL.CNot p=>condF fa p (negb pol) end.
Definition condAll fa c pol := condF (addLoads fa (loadsC c pol)) c pol.
Definition setFact fa x e := let fa':=kill (addLoads fa (loads e)) x in
  match hiE (hi fa) e with Some n=>Facts (lt fa') ((x,n)::hi fa')|None=>fa' end.
Fixpoint filterMap {A B} (f : A -> option B) xs := match xs with
  | []=>[] | x::xs=>match f x with Some y=>y::filterMap f xs|None=>filterMap f xs end end.
Definition joinF a b := match a,b with
  | None,b=>b | a,None=>a
  | Some f,Some g=>Some (Facts
      (filter (fun x=>existsb (fun y=>keyEq (fst x) (fst y) && beqP (snd x) (snd y)) (lt g)) (lt f))
      (filterMap (fun xn=>option_map (fun m=>(fst xn,N.max (snd xn) m)) (hiLookup (fst xn) (hi g))) (hi f))) end.
Fixpoint writes s := match s with
  | AguaL.Assign x _ | AguaL.Scan8 x _ _ _ _=>[x] | AguaL.Call xs _ _=>xs
  | AguaL.Seq s t | AguaL.Ite _ s t=>writes s++writes t
  | AguaL.While _ s=>writes s | _=>[] end.
Fixpoint hasBrk s := match s with
  | AguaL.Break=>true | AguaL.Seq s t | AguaL.Ite _ s t=>hasBrk s || hasBrk t | _=>false end.
Definition headF fa s := option_map (fun f=>killAll f (writes s)) fa.
Fixpoint postF fa s := match fa with
  | None=>None | Some fa=>match s with
    | AguaL.Skip=>Some fa | AguaL.Assign x e=>Some (setFact fa x e)
    | AguaL.St8 a i e=>Some (addLt (addLoads fa (loads i++loads e)) (KB a) i)
    | AguaL.St64 a i e=>Some (addLt (addLoads fa (loads i++loads e)) (KW (AguaL.tier0 a)) i)
    | AguaL.St64T a t i e=>let fa:=addLoads fa (loads t++loads i++loads e) in
        Some (match keyT a t with Some k=>addLt fa k i|None=>fa end)
    | AguaL.St32T a t i e=>let fa:=addLoads fa (loads t++loads i++loads e) in
        Some (match key32 a t with Some k=>addLt fa k i|None=>fa end)
    | AguaL.GSet _ e=>Some (addLoads fa (loads e))
    | AguaL.Seq s t=>postF (postF (Some fa) s) t
    | AguaL.Ite c s t=>joinF (postF (Some (condAll fa c true)) s) (postF (Some (condAll fa c false)) t)
    | AguaL.While c s=>let f':=killAll fa (writes s) in Some (if hasBrk s then f' else condAll f' c false)
    | AguaL.Break | AguaL.Return _ | AguaL.Stop _=>None
    | AguaL.Call xs _ args=>Some (killAll (addLoads fa (flat_map loads args)) xs)
    | AguaL.Scan8 x _ _ _ _=>Some (kill fa x)
    | AguaL.Copy64 _ _ _ _ _ | AguaL.Copy8W _ _ _ _ _=>Some fa end end.
Definition safeIdx fa k i mn := match fa with
  | None=>false | Some fa=>(match hiE (hi fa) i with Some n=>N.leb n (N.of_nat mn)|None=>false end) ||
    match k with Some k=>existsb (fun f=>keyEq (fst f) k && beqP (snd f) i) (lt fa)|None=>false end end.
End AguaLBce.
