(** Apply the nested multiplication argument to the actual nat_pow_lit
    path. Both early returns and the optional exponent read are allowed
    in prefixes, without assuming that a prefix can finish. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLBceLoads
  AguaLArenaPool AguaLFrontIdGet AguaLPendingDriver AguaLPendingScratchPool
  AguaLPendingLqPath AguaLPendingPoolPow AguaLPendingSlicePower
  AguaLPendingSliceTrace AguaLPendingSliceBypass AguaLPendingSliceOwners
  AguaLPendingSliceCursor AguaLPendingSliceROM AguaLPendingSliceHandoff
  AguaCheckerSourceProgram AguaCheckerSourcePart034.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLBceLoads
  AguaLArenaPool AguaLFrontIdGet AguaLPendingDriver AguaLPendingScratchPool
  AguaLPendingLqPath AguaLPendingSlicePower
  AguaLPendingSliceTrace AguaLPendingSliceBypass AguaLPendingSliceOwners
  AguaLPendingSliceCursor AguaLPendingSliceROM AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSlicePowLit.
Local Notation P := AguaCheckerSourceProgram.

Definition capture a b :=
  match a with
  | Call [j;l] f _ => Nat.eqb j 5 && Nat.eqb l 6 && String.eqb f "nat_pow" && follows 5 false b
  | _ => false
  end.
Fixpoint seek c :=
  match c with
  | Seq a b => silent a && (seek b || capture a b)
  | _ => silent c
  end.
Lemma code : lookup P "nat_pow_lit" = Some AguaCheckerSourceFn1111.
Proof. reflexivity. Qed.
Lemma pinned : seek (body AguaCheckerSourceFn1111) = true.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke.
Lemma capture_at input pins owner k a b s t :
  AtEntries input pins multiply -> capture a b = true ->
  site abiFuelM (loaded input pins) owner (Datatypes.S k) a s ->
  step P (exec P k) a s = Ok (Normal,t) -> Verified (Datatypes.S k) b t.
Proof.
  intros Entries Check Path Run.
  destruct a as [|x e|a i e|a i e|a d|cond a d|cond a|
    |es|ys f args|e|g e|a tier i e|d i src r n|d i src r n|x src i e classes|a tier i e];
    cbn [capture] in Check; try discriminate Check.
  destruct ys as [|j [|l [|y ys]]]; try discriminate Check.
  apply andb_true_iff in Check as [Call Suffix]. apply andb_true_iff in Call as [Pair Name].
  apply andb_true_iff in Pair as [A B]. apply Nat.eqb_eq in A. apply Nat.eqb_eq in B.
  apply String.eqb_eq in Name. subst j l f.
  cbn [step] in Run. destruct (bind_ok Run) as [values [Args More]].
  destruct (bind_ok More) as [[vs mid] [CallAt Done]].
  pose proof (AguaLPendingSlicePower.returned input pins Entries k values s vs mid
    (@Descend "check_a" abiFuelM [W 0] (loaded input pins) owner k
      [5%nat;6%nat] "nat_pow" args s values _ Path Args AguaLPendingPoolPow.code)
    CallAt) as Low.
  injection Done as Last. subst t.
  apply (follow (Datatypes.S k) 5 false b _ Suffix).
  exact Low.
Qed.
Lemma reached input pins owner k c s :
  AtEntries input pins multiply ->
  site abiFuelM (loaded input pins) owner k c s ->
  owner = "nat_pow_lit" -> seek c = true \/ Verified k c s.
Proof.
  intros Entries Path. unfold site in Path.
  induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Chosen.
  - discriminate Chosen.
  - right. destruct (IH Chosen) as [Search|Good].
    + cbn [seek] in Search. apply andb_true_iff in Search as [A _]. exact (quiet (Datatypes.S k) c s A).
    + exact (proj1 Good).
  - destruct (IH Chosen) as [Search|Good].
    + cbn [seek] in Search. apply andb_true_iff in Search as [_ Next].
      apply orb_true_iff in Next as [Continue|Capture]; [left;exact Continue|].
      right. exact (capture_at input pins owner k c d s mid Entries Capture
        (@First "check_a" abiFuelM [W 0] (loaded input pins) owner k c d s Parent) Prefix).
    + right. exact (proj2 Good mid Prefix).
  - right. destruct (IH Chosen) as [Search|Good].
    + cbn [seek silent] in Search. apply andb_true_iff in Search as [A B].
      apply quiet. destruct b; assumption.
    + destruct b; [exact (proj1 Good)|exact (proj2 Good)].
  - right. apply quiet. destruct (IH Chosen) as [Search|Good]; [exact Search|exact Good].
  - destruct (IH Chosen) as [Search|Good]; [left;exact Search|right;exact Good].
  - left. subst name. rewrite code in Lookup. injection Lookup as Eq. subst fd. exact pinned.
Qed.

Definition entries f := AguaLPendingSliceROM.entries f || multiply f.
Definition accounted f := AguaLPendingSliceROM.accounted f || String.eqb f "nat_pow_lit".
Theorem remaining input pins m :
  AtEntries input pins entries -> Rest input pins m accounted -> Remaining input pins m.
Proof.
  intros Entries Other.
  assert (Earlier : AtEntries input pins AguaLPendingSliceROM.entries).
  { intros owner fd k xs h Pick Find Path. refine (Entries owner fd k xs h _ Find Path).
    unfold entries. rewrite Pick. reflexivity. }
  assert (Products : AtEntries input pins multiply).
  { intros owner fd k xs h Pick Find Path. refine (Entries owner fd k xs h _ Find Path).
    unfold entries. rewrite Pick,orb_true_r. reflexivity. }
  refine (AguaLPendingSliceROM.remaining input pins m Earlier _).
  intros owner k outputs f name writer prefix args s replies t i o n
    Row PlaceAt Allowed Open NotSelected Path Args Run New.
  destruct (String.eqb owner "nat_pow_lit") eqn:Owner.
  - apply String.eqb_eq in Owner.
    destruct (reached _ _ _ _ _ _ Products Path Owner) as [Search|Good].
    + destruct PlaceAt; discriminate Search.
    + pose proof (front_id_ld64 _ _ _ _ (proj1 (proj2 (proj2 New)))) as Off.
      left. destruct PlaceAt; exact (Good _ Args Off).
  - assert (NotAccounted : accounted owner = false) by
      (unfold accounted; rewrite NotSelected,Owner; reflexivity).
    exact (Other _ _ _ _ _ _ _ _ _ _ _ _ _ _ Row PlaceAt Allowed Open NotAccounted Path Args Run New).
Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> AtEntries input pins entries -> Rest input pins m accounted -> Ready m.
Proof.
  intros Hand At Other.
  exact (AguaLPendingSliceOwners.ready _ _ _ _ Hand (remaining _ _ _ At Other)).
Qed.
End AguaLPendingSlicePowLit.
Print Assumptions AguaLPendingSlicePowLit.pinned AguaLPendingSlicePowLit.capture_at
  AguaLPendingSlicePowLit.reached AguaLPendingSlicePowLit.remaining AguaLPendingSlicePowLit.ready.
