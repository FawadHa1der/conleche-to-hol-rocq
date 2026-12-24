(** A depth-independent adaptive identification procedure. Every query
    in the two-stage experiment is charged to the machine budget. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SupportCost SupportSample SupportLift HiddenModel.

Definition table U ss e := map (fun s => report U s e) ss.

Lemma unique U ss e f : table U ss e = table U ss f ->
  forall s, In s ss -> report U s e = report U s f.
Proof.
  induction ss as [|t rest ih];cbn [table map];intros eq s inside;[contradiction|].
  destruct inside as [<-|mem].
  - exact (f_equal (hd (0,[])) eq).
  - apply ih;auto. exact (f_equal (@List.tl _) eq).
Qed.

Theorem identical U e f : vlevel_wf U e -> vlevel_wf U f ->
  (table U (grid U 1) e = table U (grid U 1) f <->
    forall xs, val xs e = val xs f).
Proof.
  intros we wf. split.
  - intros eq xs. destruct (covered U xs) as [s [m p]].
    rewrite <- (replay p we),<- (replay p wf),(unique eq m). reflexivity.
  - intro same. unfold table. apply map_ext_in. intros s m.
    rewrite <- (identify (binary m) we),<- (identify (binary m) wf).
    unfold signature. rewrite (same s). f_equal. apply map_ext. intro i. now rewrite same.
Qed.

Fixpoint price U ss :=
  match ss with
  | [] => 0
  | s::r => S (length (indices U s) + price U r)
  end.

Lemma size S' U :
  length (indices (S U) S') = (if 0 <? hd 0 S' then 1 else 0) + length (indices U (List.tl S')).
Proof.
  destruct S' as [|b s].
  - unfold indices. cbn [seq]. rewrite <-seq_shift.
    assert (nilseq : forall l, filter (fun i => 0 <? nth i [] 0) l = []).
    { induction l as [|[|j] l ih];cbn;auto. }
    cbn [filter nth hd List.tl]. now rewrite !nilseq.
  - unfold indices. cbn [seq filter nth hd List.tl]. rewrite <-seq_shift.
    assert (shift : forall l, length (filter (fun i => 0 <? nth i (b::s) 0) (map S l)) =
      length (filter (fun i => 0 <? nth i s 0) l)).
    { induction l as [|a l ih];[reflexivity|].
      cbn [map filter nth]. destruct (0 <? nth a s 0);cbn [length];[f_equal|];exact ih. }
    destruct (0 <? b);cbn [length Nat.add];[f_equal|];apply shift.
Qed.

Lemma price_app U ss ts : price U (ss++ts) = price U ss + price U ts.
Proof. induction ss;cbn [app price];lia. Qed.

Lemma price_cons U b ss :
  price (S U) (map (cons b) ss) = price U ss + (if 0 <? b then length ss else 0).
Proof.
  induction ss;cbn [map price length];[destruct (0 <? b);lia|].
  rewrite size,IHss. cbn [hd List.tl]. destruct (0 <? b);lia.
Qed.

Theorem budget U : price U (grid U 1) = 2^U + U*2^(U-1).
Proof.
  induction U as [|U ih];[reflexivity|].
  change (price (S U) (map (cons 0) (grid U 1) ++ map (cons 1) (grid U 1) ++ []) = 2^(S U)+S U*2^(S U-1)).
  rewrite !price_app,!price_cons,ih,count. cbn [price Nat.ltb Nat.leb].
  replace (S U-1) with U by lia. destruct U;[reflexivity|].
  replace (S U-1) with U by lia. cbn [Nat.pow]. nia.
Qed.

(** A plan has an arbitrary finite result type in this application.
    Postcomposition by a Boolean test produces a HiddenModel.machine. *)
Inductive plan (A:Type) : nat -> Type :=
| finish (a:A) : plan A 0
| ask {n} (xs:list nat) (more:nat -> plan A n) : plan A (S n).

Fixpoint follow A n (p:plan A n) v :=
  match p with
  | finish a => a
  | ask xs rest => follow (rest (val xs v)) v
  end.

Fixpoint decide A n (p:plan A n) (f:A -> bool) : machine n :=
  match p in plan _ k return machine k with
  | finish a => stop (f a)
  | ask xs rest => query xs (fun y => decide (rest y) f)
  end.

Lemma decides A n (p:plan A n) f v : run (decide p f) v = f (follow p v).
Proof. induction p;cbn;auto. Qed.

Fixpoint collect U s c (ids:list nat) A n :
  (list (nat*nat) -> plan A n) -> plan A (length ids + n) :=
  match ids as js return (list (nat*nat) -> plan A n) -> plan A (length js + n) with
  | [] => fun k => k []
  | i::r => fun k => ask (boost U s i c) (fun y =>
      @collect U s c r A n (fun l => k ((i,y-c)::l)))
  end.

Lemma collection U s c ids A n v : forall k:list (nat*nat) -> plan A n,
  follow (collect U s c ids k) v =
  follow (k (map (fun i => (i,val (boost U s i c) v - c)) ids)) v.
Proof.
  induction ids;intro k;[reflexivity|]. cbn [collect follow]. rewrite IHids. reflexivity.
Qed.

Fixpoint survey U ss A : (list data -> A) -> plan A (price U ss) :=
  match ss as ts return (list data -> A) -> plan A (price U ts) with
  | [] => fun k => finish (k [])
  | s::r => fun k => ask s (fun c => collect U s c (indices U s)
      (fun l => @survey U r A (fun t => k ((c,l)::t))))
  end.

Lemma surveyed U ss A v : vlevel_wf U v -> incl ss (grid U 1) ->
  forall k:list data -> A, follow (survey U ss k) v = k (table U ss v).
Proof.
  intros wf. induction ss as [|s rest ih];intros sub k;[reflexivity|].
  cbn [survey follow]. rewrite collection,ih by (intros x m;apply sub;now right).
  pose proof (binary (sub s (or_introl eq_refl))) as p.
  change (k (signature U s v :: table U rest v) = k (report U s v :: table U rest v)).
  now rewrite (identify p wf).
Qed.

Definition learn U := survey U (grid U 1) (@id (list data)).

Theorem correct U v : vlevel_wf U v -> follow (learn U) v = table U (grid U 1) v.
Proof. intro w. apply surveyed;auto. apply incl_refl. Qed.

Print Assumptions unique.
Print Assumptions identical.
Print Assumptions size.
Print Assumptions price_app.
Print Assumptions price_cons.
Print Assumptions budget.
Print Assumptions decides.
Print Assumptions collection.
Print Assumptions surveyed.
Print Assumptions correct.
