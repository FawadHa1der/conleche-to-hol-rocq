(** A single tag in each lambda body changes the raw forwarding
    grammar but preserves the exact public checking thresholds for
    the whole graph and each closed identity call. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower
  ComposeData ComposeTable.
From Joint Require AfterRun BottomCheck ComposeAdmit ComposePublic SpineInfer.
From Bridge Require Chronology Double.
From Peel Require Hidden Lookup.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma bounded a gs w x :
  Chronology.uses (Chronology.present (Hidden.rows a gs)) (calls w x) ->
  below (length gs) w.
Proof.
  rewrite Double.spell. intro used. apply Forall_forall. intros i mem.
  pose proof (@Chronology.references _ _ _ used (index i) (in_map index w i mem)) as yes.
  destruct (lt_dec i (length gs)) as [lt|late];[exact lt|]. exfalso. apply yes.
  pose proof (@ComposeTable.fresh a gs i ltac:(lia)) as old.
  rewrite <-Hidden.recover,Lookup.lookup in old. now destruct (find_decl _ _).
Qed.

Lemma required a gs w f :
  check f (Hidden.rows a gs) [] empty_context (Hidden.tagged a w) (paint (D a))=Accept tt ->
  below (length gs) w /\ ComposeAdmit.price a w<=f.
Proof.
  intro hit. pose proof (@Chronology.checked _ _ _ _ _ _ _ hit) as used.
  assert (vis:below (length gs) w) by exact (@bounded a gs w (EBVar 0) (proj2 used)).
  split;[exact vis|].
  destruct f as [|[|n]].
  - unfold check in hit. rewrite BottomCheck.sort in hit. discriminate.
  - unfold check in hit. rewrite BottomCheck.sort in hit. discriminate.
  - rewrite (@Hidden.checking a gs w n vis),ComposeAdmit.checking in hit.
    change ((if ComposeAdmit.test (length gs) w
             then if ComposeAdmit.price a w<=?S (S n) then Accept tt else Decline OutOfFuel
             else Reject UnknownConstant)=Accept tt) in hit.
    destruct (ComposeAdmit.test _ _);[|discriminate].
    destruct (Nat.leb_spec (ComposeAdmit.price a w) (S (S n)));[assumption|discriminate].
Qed.

Lemma insert a gs w f out :
  admit f (Hidden.rows a gs) (Hidden.ask a (length gs) w)=Accept out <->
  below (length gs) w /\ ComposeAdmit.price a w<=f /\ out=Hidden.rows a (w::gs).
Proof.
  split.
  - intro ok. pose proof ok as raw. unfold Hidden.ask,exposed,submit,admit in raw.
    apply Chronology.bind_ok in raw as (u & _ & raw).
    apply Chronology.bind_ok in raw as (v & _ & raw).
    apply Chronology.bind_ok in raw as ([] & hit & _).
    destruct (@required a gs w f hit) as [vis fee]. split;[exact vis|]. split;[exact fee|].
    rewrite (@Hidden.insert a gs w f vis fee) in ok. now injection ok.
  - intros [vis [fee ->]]. exact (@Hidden.insert a gs w f vis fee).
Qed.

Theorem public a gs f out :
  check_declarations f [] (Hidden.inputs a gs)=Accept out <->
  valid gs /\ ComposeAdmit.limit a gs<=f /\ out=Hidden.rows a gs.
Proof.
  split;[|intros [ok [fee ->]];now apply Hidden.public].
  induction gs as [|w gs ih] in out|-*.
  - intro eq. injection eq as <-. split;[exact I|split;[apply Nat.le_0_l|reflexivity]].
  - cbn [Hidden.inputs valid ComposeAdmit.limit]. rewrite AfterRun.snoc,Nat.max_lub_iff.
    intros (mid & old & one). apply ih in old as [ok [room ->]]. apply insert in one. tauto.
Qed.

Lemma same b gs w f : below (length gs) w ->
  check f (Hidden.rows (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=
  check f (table (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b)).
Proof.
  intro ok. rewrite (spine (D b)).
  rewrite (@SpineInfer.checking _ _ [] _ _ _ (@Hidden.found (D b) gs w ok)),
    (@SpineInfer.checking _ _ [] _ _ _ (@ComposeTable.found (D b) gs w ok)).
  reflexivity.
Qed.

Theorem query b gs w f :
  check f (Hidden.rows (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=Accept tt <->
  below (length gs) w /\ ComposePublic.price b w<=f.
Proof.
  split.
  - intro hit. pose proof (@bounded _ _ _ _ (@Chronology.checked _ _ _ _ _ _ _ hit)) as ok.
    rewrite (@same b gs w f ok) in hit. now apply ComposePublic.accepted.
  - intros [vis fee]. rewrite (@same b gs w f vis). now apply ComposePublic.accepted.
Qed.

Theorem site b gs w f :
  (check_declarations f [] (Hidden.inputs (D b) gs)=Accept (Hidden.rows (D b) gs) /\
   check f (Hidden.rows (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=Accept tt) <->
  valid gs /\ below (length gs) w /\ ComposePublic.charge b gs w<=f.
Proof. unfold ComposePublic.charge. rewrite public,query,Nat.max_lub_iff. tauto. Qed.

Print Assumptions bounded.
Print Assumptions required.
Print Assumptions insert.
Print Assumptions public.
Print Assumptions same.
Print Assumptions query.
Print Assumptions site.
