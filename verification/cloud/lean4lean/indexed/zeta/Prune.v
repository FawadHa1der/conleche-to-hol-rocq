(** Backwards exclusion with simultaneous multiplicities. A peak
    bounds the remaining sum. Equal weights impose divisibility.
    Failure at any depth is sound. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From Joint Require Import ComposeData.
From Slots Require Import Implement.
From Zeta Require Import Demand.
From Zeta Require Enumerate Cap.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition divides ws d :=
  match ws with
  | []=>N.eqb d 0
  | t::v=>if negb (N.eqb t 0) && forallb (N.eqb t) v
          then N.eqb (N.modulo d t) 0 else true
  end.

Lemma factor ss ws d t : bill ss ws d -> forallb (N.eqb t) ws=true ->
  exists n,d=(n*t)%N.
Proof.
  induction 1 as [|x w ws p mem rest ih];[intros;now exists 0%N|].
  cbn [forallb]. rewrite andb_true_iff,N.eqb_eq.
  intros [<- yes]. destruct (ih yes) as [n ->].
  exists (N.of_nat x+n)%N. rewrite N.mul_add_distr_r,N.mul_comm. reflexivity.
Qed.

Lemma valid_divisor ss ws d : bill ss ws d -> divides ws d=true.
Proof.
  intro h. unfold divides. destruct ws as [|t v];[inversion h;reflexivity|].
  destruct (_ && _) eqn:good;[|reflexivity].
  apply andb_true_iff in good as [nz all]. apply negb_true_iff,N.eqb_neq in nz.
  destruct (@factor _ _ _ t h ltac:(cbn [forallb];now rewrite N.eqb_refl)) as [n eq].
  now rewrite eq,N.Div0.mod_mul.
Qed.

Lemma ceiling gs r c ws d : expense gs<=c -> length gs<=r ->
  bill (scores gs) ws d -> (d<=total ws*Cap.peak r c)%N.
Proof.
  intros room size h. apply (maximum h).
  intros x mem. destruct (In_nth _ _ 0 mem) as [i [_ <-]].
  exact (@Cap.bound gs r c i room size).
Qed.

Fixpoint possible (k r c:nat) (ws:list N) (d:N) : bool :=
  if N.leb d (total ws * Cap.peak r c) then
    if divides ws d then
    match r with
    | 0=>true
    | S n=>if N.eqb d 0 then true else
      existsb (fun p=>
        let '(t,v):=p in
        if N.eqb t 0 then possible k n c v d
        else if N.leb t d then
          existsb (fun l=>possible k n (c-l) (repeat t l++v) (d-t)%N)
            (seq 0 (S (Nat.min c k)))
        else false) (subsets ws)
    end else false
  else false.

Theorem sound k r c gs ws d : valid gs -> Enumerate.wide k gs ->
  expense gs<=c -> length gs<=r -> bill (scores gs) ws d -> possible k r c ws d=true.
Proof.
  induction r as [|r ih] in gs,ws,c,d|-*;intros ok width room size cost;
    cbn [possible]; rewrite (proj2 (N.leb_le _ _) (@ceiling _ _ _ _ _ room size cost)),
      (valid_divisor cost);[reflexivity|].
  destruct gs as [|u gs].
  { inversion cost;[now rewrite N.eqb_refl|contradiction]. }
  destruct (N.eqb d 0);[reflexivity|].
  destruct ok as [vis good]. inversion width as [|? ? small old];subst.
  change (length u+expense gs<=c) in room. cbn [length] in size.
  destruct (@peel gs u ws d vis cost) as (t & v & member & low & next).
  apply existsb_exists. exists (t,v). split;[assumption|].
  destruct (N.eqb_spec t 0) as [->|ne].
  - rewrite N.sub_0_r in next. exact (@ih c gs v d good old ltac:(lia) ltac:(lia) next).
  - rewrite (proj2 (N.leb_le _ _) low). apply existsb_exists. exists (length u).
    split;[apply in_seq;lia|]. exact (@ih (c-length u) gs _ _ good old ltac:(lia) ltac:(lia) next).
Qed.

Theorem reject k r c gs d : possible k r c [1%N] (N.of_nat d)=false ->
  valid gs -> Enumerate.wide k gs -> expense gs<=c -> In d (scores gs) -> r<length gs.
Proof.
  intros no ok width cost mem. apply Nat.nle_gt. intro short.
  pose proof (@sound k r c gs _ _ ok width cost short (@singleton _ _ mem)). congruence.
Qed.

Print Assumptions factor.
Print Assumptions valid_divisor.
Print Assumptions ceiling.
Print Assumptions sound.
Print Assumptions reject.
