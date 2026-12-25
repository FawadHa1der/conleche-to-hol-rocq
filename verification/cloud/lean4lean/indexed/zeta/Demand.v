(** Work backwards. The unresolved demands are the multiplicities
    of references to earlier rows. A row selected several times
    must charge every copy for the same word. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From Joint Require Import ComposeData.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Inductive bill (ss:list nat) : list N -> N -> Prop :=
| empty : bill ss [] 0%N
| add : forall x w ws d, In x ss -> bill ss ws d ->
    bill ss (w::ws) (w*N.of_nat x+d)%N.

Definition total := fold_right N.add 0%N.

Lemma maximum ss ws d : bill ss ws d -> forall a:N,
  (forall x,In x ss -> (N.of_nat x<=a)%N) -> (d<=total ws*a)%N.
Proof.
  induction 1;intros a cap;[reflexivity|].
  specialize (IHbill a cap). specialize (cap x H). change (w*N.of_nat x+d<=(w+total ws)*a)%N.
  rewrite N.mul_add_distr_r. now apply N.add_le_mono;[apply N.mul_le_mono_l|].
Qed.

Definition choose (w:N) (p:N*list N) :=
  let '(t,v):=p in [(w+t,v);(t,w::v)]%N.
Fixpoint subsets (ws:list N) : list (N*list N) :=
  match ws with
  | []=>[(0%N,[])]
  | w::rest=>flat_map (choose w) (subsets rest)
  end.

Lemma separate ss y ws d : bill (ss++[y]) ws d ->
  exists t v p,In (t,v) (subsets ws) /\ bill ss v p /\ d=(t*N.of_nat y+p)%N.
Proof.
  induction 1 as [|x w ws d mem sub (t&v&p&hit&rest&eq)].
  - exists 0%N,[],0%N. split;[now left|split;constructor].
  - cbn [subsets]. apply in_app_or in mem as [old|[<-|[]]].
    + exists t,(w::v),(w*N.of_nat x+p)%N. split.
      * apply in_flat_map. exists (t,v). split;[assumption|right;now left].
      * split;[now constructor|lia].
    + exists (w+t)%N,v,p. split.
      * apply in_flat_map. exists (t,v). split;[assumption|now left].
      * split;[assumption|rewrite N.mul_add_distr_r;lia].
Qed.

Lemma distribute gs u t v p :
  below (length gs) u -> bill (scores gs) v p ->
  bill (scores gs) (repeat t (length u)++v) (t*N.of_nat (pay (scores gs) u)+p)%N.
Proof.
  intros all old. induction all as [|i u lt _ ih].
  - cbn [pay]. change (bill (scores gs) ([]++v) (t*0+p)%N). rewrite N.mul_0_r,N.add_0_l. exact old.
  - cbn [pay length repeat app]. rewrite Nat2N.inj_add,N.mul_add_distr_l,<-N.add_assoc.
    constructor;[apply nth_In;now rewrite scores_length|exact ih].
Qed.

Theorem peel gs u ws d :
  below (length gs) u -> bill (scores (u::gs)) ws d ->
  exists t v,In (t,v) (subsets ws) /\ (t<=d)%N /\
    bill (scores gs) (if N.eqb t 0 then v else repeat t (length u)++v) (d-t)%N.
Proof.
  intros vis hit. cbn [scores] in hit.
  destruct (@separate (scores gs) (S (pay (scores gs) u)) ws d hit)
    as (t & v & p & get & rest & eq).
  rewrite Nat2N.inj_succ,N.mul_succ_r in eq. exists t,v. split;[assumption|].
  split;[lia|]. destruct (N.eqb_spec t 0) as [->|ne].
  - replace (d-0)%N with p by lia. assumption.
  - replace (d-t)%N with (t*N.of_nat (pay (scores gs) u)+p)%N by lia.
    now apply distribute.
Qed.

Lemma singleton ss x : In x ss -> bill ss [1%N] (N.of_nat x).
Proof.
  intro hit. replace (N.of_nat x) with (1*N.of_nat x+0)%N by lia. constructor;[assumption|constructor].
Qed.

Print Assumptions maximum.
Print Assumptions separate.
Print Assumptions distribute.
Print Assumptions peel.
Print Assumptions singleton.
