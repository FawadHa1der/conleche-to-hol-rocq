(** Follow the third argument of apply_nstr backwards to the string
    producer in apply_str or pre_apply_str. Both remain reachable from
    check_a through arbitrary nested calls and completed prefixes. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout
  AguaLArenaPool AguaLProtectedControlCell AguaLFrontIdGet AguaLBce
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLPendingDriver
  AguaLPendingScratchPool AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceBypass AguaLPendingSliceOwners AguaLPendingSliceCursor
  AguaLPendingSliceProducers AguaLPendingSlicePowLit AguaLPendingSliceHandoff
  AguaCheckerSourceProgram AguaCheckerSourcePart001 AguaCheckerSourcePart054.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaPool AguaLProtectedControlCell
  AguaLFrontIdGet AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLPendingDriver
  AguaLPendingScratchPool AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceBypass AguaLPendingSliceOwners AguaLPendingSliceCursor
  AguaLPendingSliceProducers AguaLPendingSlicePowLit AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceApply.
Local Notation P := AguaCheckerSourceProgram.
Definition caller f := String.eqb f "apply_str" || String.eqb f "pre_apply_str".
Definition lookupCall f := existsb (String.eqb f) ["name_get";"name_fresh";"nsp_find"].
Fixpoint absent c :=
  match c with
  | Seq a b | Ite _ a b => absent a && absent b
  | While _ a => absent a
  | Call _ f _ => negb (String.eqb f "apply_nstr")
  | _ => true
  end.
Definition checked (p : program) :=
  forallb (fun e => caller (fst e) || absent (body (snd e))) p.
Lemma users : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed : ControlClosed (W 1) lookupCall P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma apply_code : lookup P "apply_nstr" = Some AguaCheckerSourceFn0039.
Proof. reflexivity. Qed.
Lemma live_code : lookup P "apply_str" = Some AguaCheckerSourceFn0041.
Proof. reflexivity. Qed.
Lemma pre_code : lookup P "pre_apply_str" = Some AguaCheckerSourceFn1728.
Proof. reflexivity. Qed.
Lemma away p : checked p = true -> forall f fd,
  caller f = false -> lookup p f = Some fd -> absent (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd No Find; [discriminate|].
  cbn [checked forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst f. injection Find as Eq. subst fd.
    rewrite No in Head. exact Head.
  - exact (IH Tail f fd No Find).
Qed.

Local Opaque AguaCheckerSourceProgram abiFuelM W U invoke exec.
Fixpoint Carries k c s {struct c} : Prop :=
  match c with
  | Seq a b => Carries k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Carries k b t
  | Ite _ a b => Carries k a s /\ Carries k b s
  | While _ a => absent a = true
  | Call _ f args => forall values, f = "apply_nstr" -> evalArgs args s = Ok values ->
      Saved 2 false (State (heap s) (localsInit values))
  | _ => True
  end.
Lemma unused k c s : absent c = true -> Carries k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good; cbn [absent] in Good; cbn [Carries]; try exact I.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa s A)|].
    intros t _. exact (IHb t B).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact Good.
  - intros vs Same. subst f. discriminate Good.
Qed.
Lemma passing k c d e tail s :
  Saved 5 false s -> keeps 5 c = true -> keeps 5 d = true ->
  absent c = true -> absent d = true -> absent tail = true ->
  Carries k (Seq c (Seq d
    (Seq (Call e "apply_nstr" [Var 0;Var 1;Var 5;Var 6]) tail))) s.
Proof.
  intros Old C D A B End. split; [exact (unused k c s A)|].
  intros t One. split; [exact (unused k d t B)|]. intros u Two.
  split; [|intros v _;exact (unused k tail v End)].
  intros vs _ Args. cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst vs.
  pose proof (save_local _ _ _ _ _ _ D (save_local _ _ _ _ _ _ C Old One) Two) as Still.
  exact Still.
Qed.
Lemma producer f fd k s :
  lookup P f = Some fd -> (caller f = true -> Cursor (heap s)) -> Carries k (body fd) s.
Proof.
  intros Find. destruct (caller f) eqn:Owner; intro Cur.
  2: { exact (unused k _ s (away P users f fd Owner Find)). }
  specialize (Cur eq_refl). unfold caller in Owner.
  apply orb_true_iff in Owner as [Live|Pre].
  - apply String.eqb_eq in Live. subst f. rewrite live_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn0041].
    split; [apply unused;reflexivity|]. intros t Check.
    assert (Still : Cursor (heap t)).
    { eapply frame; [| |exact Cur|exact Check]; reflexivity. }
    split; [apply unused;reflexivity|]. intros u CallAt.
    assert (Saved5 : Saved 5 false u).
    { eapply output; [| |exact Still|exact CallAt]; reflexivity. }
    apply passing; [exact Saved5|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity].
  - apply String.eqb_eq in Pre. subst f. rewrite pre_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1728].
    split; [apply unused;reflexivity|]. intros t Check.
    assert (Still : Cursor (heap t)).
    { eapply frame; [| |exact Cur|exact Check]; reflexivity. }
    split; [apply unused;reflexivity|]. intros u CallAt.
    assert (Saved5 : Saved 5 false u).
    { eapply output; [| |exact Still|exact CallAt]; reflexivity. }
    apply passing; [exact Saved5|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity].
Qed.
Lemma preserve k c s t :
  controlSafeb (W 1) lookupCall c = true -> ~ In 2%nat (AguaLBce.writes c) ->
  Saved 2 false s -> step P (exec P k) c s = Ok (Normal,t) -> Saved 2 false t.
Proof.
  intros Ctrl No Old Run.
  pose proof (post_locals (@fsound_stepExec P k c s AguaLBce.empty Normal t Run
    (holds_empty s)) 2%nat No) as Same.
  assert (Off : Flag (heap t) = Flag (heap s)).
  { rewrite <- exec_unroll in Run. exact (exec_control_preserved _ _ P _ closed _ _ _ _ Ctrl Run). }
  unfold Saved. rewrite Off,Same. exact Old.
Qed.
Lemma receiver k s : Saved 2 false s -> Verified k (body AguaCheckerSourceFn0039) s.
Proof.
  intros Old. cbn [body AguaCheckerSourceFn0039].
  split; [exact I|]. intros a A.
  assert (One : Saved 2 false a).
  { eapply preserve; [| |exact Old|exact A]; [reflexivity|intros [Bad|[]]; discriminate Bad]. }
  split; [exact I|]. intros b B.
  assert (Two : Saved 2 false b).
  { eapply preserve; [| |exact One|exact B]; [reflexivity|intros [Bad|[]]; discriminate Bad]. }
  eapply (follow k 2 false); [reflexivity|exact Two].
Qed.

Lemma reached input pins owner k c s :
  AtEntries input pins caller -> site abiFuelM (loaded input pins) owner k c s ->
  Carries k c s /\ (owner = "apply_nstr" -> Verified k c s).
Proof.
  intros Entries Path. unfold site in Path.
  induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - split; [apply (producer _ _ _ _ Lookup);intros Bad;discriminate|intros Bad;discriminate].
  - split; [exact (proj1 (proj1 IH))|]. intro Same. exact (proj1 (proj2 IH Same)).
  - split; [exact (proj2 (proj1 IH) mid Prefix)|].
    intro Same. exact (proj2 (proj2 IH Same) mid Prefix).
  - destruct b.
    + split; [exact (proj1 (proj1 IH))|]. intro Same. exact (proj1 (proj2 IH Same)).
    + split; [exact (proj2 (proj1 IH))|]. intro Same. exact (proj2 (proj2 IH Same)).
  - split; [exact (unused (Datatypes.S k) c s (proj1 IH))|].
    intro Same. exact (quiet (Datatypes.S k) c s (proj2 IH Same)).
  - split; [exact (proj1 IH)|]. intro Same. exact (proj2 IH Same).
  - split.
    + apply (producer name fd k (State (heap s) (localsInit values)) Lookup). intro Yes.
      exact (Entries name fd k values (heap s) Yes Lookup
        (@Descend "check_a" abiFuelM [W 0] (loaded input pins) owner k
          outputs name args s values fd Parent Args Lookup)).
    + intro Same. subst name. rewrite apply_code in Lookup. injection Lookup as Eq. subst fd.
      exact (receiver k _ (proj1 IH values eq_refl Args)).
Qed.

Definition entries f := AguaLPendingSlicePowLit.entries f || caller f.
Definition accounted f := AguaLPendingSlicePowLit.accounted f || String.eqb f "apply_nstr".
Theorem remaining input pins m :
  AtEntries input pins entries -> Rest input pins m accounted -> Remaining input pins m.
Proof.
  intros Entries Other.
  assert (Earlier : AtEntries input pins AguaLPendingSlicePowLit.entries).
  { intros owner fd k xs h Pick Find Path. refine (Entries owner fd k xs h _ Find Path).
    unfold entries. rewrite Pick. reflexivity. }
  assert (Strings : AtEntries input pins caller).
  { intros owner fd k xs h Pick Find Path. refine (Entries owner fd k xs h _ Find Path).
    unfold entries. rewrite Pick,orb_true_r. reflexivity. }
  refine (AguaLPendingSlicePowLit.remaining input pins m Earlier _).
  intros owner k outputs f name writer prefix args s replies t i o n
    Row PlaceAt Allowed Open NotSelected Path Args Run New.
  destruct (String.eqb owner "apply_nstr") eqn:Owner.
  - apply String.eqb_eq in Owner.
    pose proof (proj2 (reached _ _ _ _ _ _ Strings Path) Owner) as Good.
    pose proof (front_id_ld64 _ _ _ _ (proj1 (proj2 (proj2 New)))) as Off.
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
End AguaLPendingSliceApply.
Print Assumptions AguaLPendingSliceApply.users AguaLPendingSliceApply.closed
  AguaLPendingSliceApply.reached AguaLPendingSliceApply.remaining AguaLPendingSliceApply.ready.
