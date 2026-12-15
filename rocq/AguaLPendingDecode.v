(** ConAgua/Arena/DeclBase.lean and ConRon/Arena/Checker.lean. The arena
    stores a typed value group, the declaration's position in the installation
    fold, and the visibility at that position. The pending index counts only
    declarations queued for checking. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLEnvRec
  AguaLPendingCell AguaLPendingItem.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLEnvRec AguaLPendingCell.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingDecode.

Record PendingCheck := Pending { vg : ValueGroup; pos : nat; vis : nat }.
Definition defaultPending := Pending defaultVG 0 0.
Definition pdAt (pend : list PendingCheck) j :=
  nth (Z.to_nat (U j)) pend defaultPending.

(** Tiers.lean uses the live prefix of EREC. The first word of a PEND
    record is a word offset in that pool. Only fields within the referenced
    value group use the narrower arena handles. *)
Definition erecTop m := Z.to_nat (U (readWord m (tier0 1) (W 129))).
Definition erecP m := firstn (erecTop m) (words m (tier0 136)).
Definition pendCount m := Z.to_nat (U (readWord m (tier0 1) (W 130))).
Definition decPend m j : option PendingCheck :=
  let a := words m (tier0 137) in
  match natAt a (3*j) with
  | Some q =>
    match decVG (erecP m) q, natAt a (3*j+1), natAt a (3*j+2) with
    | Some group, Some position, Some visibility => Some (Pending group position visibility)
    | _, _, _ => None
    end
  | None => None
  end.

Record PendR m (pend : list PendingCheck) : Prop := {
  count : pendCount m = List.length pend;
  recs : forall j, j < List.length pend -> decPend m j = Some (nth j pend defaultPending);
  count_bound : (Z.of_nat (pendCount m) <= pendingLimit)%Z
}.

Local Opaque U W add mul readWord decVG.

Theorem decPend_spec m j pc :
  decPend m j = Some pc <->
  exists g i v,
    nth_error (words m (tier0 137)) (3*j) = Some g /\
    nth_error (words m (tier0 137)) (3*j+1) = Some i /\
    nth_error (words m (tier0 137)) (3*j+2) = Some v /\
    decVG (erecP m) (Z.to_nat (U g)) = Some (vg pc) /\
    Z.to_nat (U i) = pos pc /\ Z.to_nat (U v) = vis pc.
Proof.
  unfold decPend, natAt. cbn zeta. split.
  - destruct (nth_error (words m (tier0 137)) (3*j)) as [g|]; [|discriminate].
    cbn [option_map].
    destruct (decVG (erecP m) (Z.to_nat (U g))) as [group|] eqn:Group; [|discriminate].
    destruct (nth_error (words m (tier0 137)) (3*j+1)) as [i|]; [|discriminate].
    destruct (nth_error (words m (tier0 137)) (3*j+2)) as [v|]; [|discriminate].
    cbn [option_map]. intro Decode. injection Decode as Same. subst pc.
    exists g,i,v. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Group|]. split; reflexivity.
  - destruct pc as [group position visibility].
    intros (g & i & v & G & I & V & Dec & Pos & Vis).
    cbn [vg pos vis] in Dec, Pos, Vis. rewrite G,I,V. cbn [option_map].
    rewrite Dec, Pos, Vis. reflexivity.
Qed.

(** PhaseBT.lean, pend_rdW. The guard is strict at a visited index,
    even though the count itself can equal the limit. *)
Theorem pend_rdW m pend j :
  PendR m pend -> Z.to_nat (U j) < List.length pend ->
  decVG (erecP m) (Z.to_nat (U (readWord m (tier0 137) (mul (W 3) j)))) =
    Some (vg (pdAt pend j)) /\
  Z.to_nat (U (readWord m (tier0 137) (add (mul (W 3) j) (W 2)))) =
    vis (pdAt pend j).
Proof.
  intros [Count Recs Bound] Inside.
  assert (Small : (U j < 4611686018427387904)%Z).
  { rewrite Count in Bound. unfold pendingLimit in Bound. pose proof (U_range j). lia. }
  destruct (AguaLPendingItem.addresses j Small) as [Base Last].
  assert (Low : Z.to_nat (U (mul (W 3) j)) = 3 * Z.to_nat (U j)).
  { rewrite Base. pose proof (U_range j). lia. }
  assert (High : Z.to_nat (U (add (mul (W 3) j) (W 2))) = 3 * Z.to_nat (U j) + 2).
  { rewrite Last. pose proof (U_range j). lia. }
  destruct (proj1 (decPend_spec _ _ _) (Recs _ Inside))
    as (g & i & v & G & I & V & Group & Position & Visible).
  rewrite !read_word_nat, Low, High. unfold readAt. rewrite G,V.
  exact (conj Group Visible).
Qed.

(** A growing live pool preserves existing successful record decodes.
    No equality of the free parts of the two heaps is required. *)
Theorem recs_ext m m' j pc :
  ArrExt (erecP m) (erecP m') ->
  (forall k, k < 3*j+3 ->
    nth_error (words m' (tier0 137)) k = nth_error (words m (tier0 137)) k) ->
  decPend m j = Some pc -> decPend m' j = Some pc.
Proof.
  intros Ext Same Decode.
  destruct (proj1 (decPend_spec _ _ _) Decode) as (g & i & v & G & I & V & Group & Pos & Vis).
  apply decPend_spec. exists g,i,v.
  rewrite (Same (3*j) ltac:(lia)), (Same (3*j+1) ltac:(lia)), (Same (3*j+2) ltac:(lia)).
  exact (conj G (conj I (conj V (conj (decVG_ext _ _ _ _ Ext Group) (conj Pos Vis))))).
Qed.

Theorem frame m m' pend :
  pendCount m' = pendCount m -> words m' (tier0 137) = words m (tier0 137) ->
  ArrExt (erecP m) (erecP m') -> PendR m pend -> PendR m' pend.
Proof.
  intros C P Ext [Count Recs Bound]. constructor.
  - rewrite C. exact Count.
  - intros j Inside. eapply recs_ext; [exact Ext|intros; rewrite P; reflexivity|apply Recs, Inside].
  - rewrite C. exact Bound.
Qed.

End AguaLPendingDecode.
Print Assumptions AguaLPendingDecode.pend_rdW.
Print Assumptions AguaLPendingDecode.frame.
