(** Exact total variable renaming from pinned Arena/ConsLib.lean. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL.
Import ListNotations AguaL.
Unset Implicit Arguments.
Module AguaLMapSource.
Fixpoint mapE (f:nat->nat) e := match e with
| Const w=>Const w|Var x=>Var (f x)
| Binary op a b=>Binary op (mapE f a) (mapE f b)
| Ld8 a i=>Ld8 a (mapE f i)|Ld64 a i=>Ld64 a (mapE f i)
| Len8 a=>Len8 a|Len64 a=>Len64 a
| CmpW c a b=>CmpW c (mapE f a) (mapE f b)
| Ldc d i=>Ldc d (mapE f i)|Glob g=>Glob g
| Ld64T a t i=>Ld64T a (mapE f t) (mapE f i)
| Len64T a t=>Len64T a (mapE f t)
| Ld8x8 s i=>Ld8x8 s (mapE f i)
| Ld32T a t i=>Ld32T a (mapE f t) (mapE f i)
| Ld32H a t i hi=>Ld32H a (mapE f t) (mapE f i) hi end.
Definition mapW f a := match a with Plain a=>Plain a|Tier a t=>Tier a (mapE f t) end.
Fixpoint mapC f c := match c with
| Compare c a b=>Compare c (mapE f a) (mapE f b)
| CAnd p q=>CAnd (mapC f p) (mapC f q)
| COr p q=>COr (mapC f p) (mapC f q)|CNot p=>CNot (mapC f p) end.
Fixpoint mapS f s := match s with
| Skip=>Skip|Assign x e=>Assign (f x) (mapE f e)
| St8 a i e=>St8 a (mapE f i) (mapE f e)
| St64 a i e=>St64 a (mapE f i) (mapE f e)
| Seq s t=>Seq (mapS f s) (mapS f t)
| Ite c s t=>Ite (mapC f c) (mapS f s) (mapS f t)
| While c s=>While (mapC f c) (mapS f s)
| Break=>Break|Return es=>Return (map (mapE f) es)
| Call xs name args=>Call (map f xs) name (map (mapE f) args)
| Stop e=>Stop (mapE f e)|GSet g e=>GSet g (mapE f e)
| St64T a t i e=>St64T a (mapE f t) (mapE f i) (mapE f e)
| Copy64 d di a si n=>Copy64 (mapW f d) (mapE f di) (mapW f a) (mapE f si) (mapE f n)
| Copy8W d di a si n=>Copy8W (mapW f d) (mapE f di) a (mapE f si) (mapE f n)
| Scan8 x a i e c=>Scan8 (f x) a (mapE f i) (mapE f e) c
| St32T a t i e=>St32T a (mapE f t) (mapE f i) (mapE f e) end.
Definition Renamed f s t := heap t=heap s /\ forall x,locals t (f x)=locals s x.
Theorem map_expr_correct e f s t : Renamed f s t -> evalE (mapE f e) t=evalE e s.
Proof.
  intros [Heap Loc]; induction e; cbn [mapE evalE]; rewrite ?IHe,?IHe1,?IHe2,?Heap,?Loc; reflexivity.
Qed.
Theorem map_cond_correct c f s t : Renamed f s t -> evalC (mapC f c) t=evalC c s.
Proof.
  intro Rel; induction c; cbn [mapC evalC]; rewrite ?IHc,?IHc1,?IHc2,?(@map_expr_correct _ _ _ _ Rel); reflexivity.
Qed.
Theorem map_warr_correct a f s t : Renamed f s t -> evalWarr (mapW f a) t=evalWarr a s.
Proof. intro Rel; destruct a; cbn [mapW evalWarr]; [reflexivity|rewrite (map_expr_correct _ _ _ _ Rel); reflexivity]. Qed.
Theorem map_args_correct es f s t : Renamed f s t -> evalArgs (map (mapE f) es) t=evalArgs es s.
Proof. intro Rel; induction es; cbn [map evalArgs]; rewrite ?IHes,?(@map_expr_correct _ _ _ _ Rel); reflexivity. Qed.
Print Assumptions map_expr_correct.
End AguaLMapSource.
