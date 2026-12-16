(** A path from the entry cursor to an actual interner.  A zero flag
    at the interner propagates backwards through completed prefixes.
    The saved local propagates forwards, even across a call changing
    CTL[0]. Neither a low flag nor a fixed cursor is assumed globally. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLProtectedControlCell AguaLFrontIdGet
  AguaLPendingDriver AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceBypass AguaLPendingSliceOwners
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLProtectedControlCell AguaLFrontIdGet
  AguaLPendingDriver AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceBypass AguaLPendingSliceOwners.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceCursor.
Local Notation P := AguaCheckerSourceProgram.

Definition Flag m := readWord m (tier0 1) (W 1).
Definition Cursor m := Flag m = W 0 -> poolTier (poolTop m) = W 0.
Definition stable name := existsb (String.eqb name)
  ["nat_add";"nat_land";"nat_lor";"nat_mul";"nat_shl";"nat_shr";"nat_sub";"nat_xor";
   "add_carry";"sub_borrow";"mac_hi";"nat_limb";"nat_trim";"spn_pool";
   "intern_lit";"lit_find";"lit_push";"lit_hash";"lit_match";"limbs_eq";
   "pool_room";"iw_pool";"dec_len"].
Lemma closed : ControlClosed (W 1) stable P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.

(** A silent loop contains no interner call in this owner. Calls into
    other owners still start a fresh check at Reach.Descend. *)
Fixpoint silent c :=
  match c with
  | Seq a b | Ite _ a b => silent a && silent b
  | While _ a => silent a
  | Call _ f _ => negb (interner f)
  | _ => true
  end.
Fixpoint Verified k c s {struct c} : Prop :=
  match c with
  | Seq a b => Verified k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Verified k b t
  | Ite _ a b => Verified k a s /\ Verified k b s
  | While _ a => silent a = true
  | Call _ f args => if interner f then
      forall vs, evalArgs args s = Ok vs -> Flag (heap s) = W 0 ->
        poolTier (offset vs) = W 0 else True
  | _ => True
  end.
Definition addr (more : bool) x := if more then add x (W 1) else x.
Definition Saved j more s :=
  Flag (heap s) = W 0 -> poolTier (addr more (locals s j)) = W 0.
Definition keeps j c :=
  controlSafeb (W 1) stable c && negb (existsb (Nat.eqb j) (AguaLBce.writes c)).
Definition correct j (more : bool) e :=
  match e with
  | Var x => negb more && Nat.eqb x j
  | Binary BAdd (Var x) (Const w) => more && Nat.eqb x j && X64Words.eqb w (W 1)
  | _ => false
  end.
Definition pointed j more (es : list expr) :=
  match es with
  | [e;_] | [_;e;_] => correct j more e
  | _ => false
  end.
Fixpoint follows j more c :=
  match c with
  | Seq a b => follows j more a && (silent b || (keeps j a && follows j more b))
  | Ite _ a b => follows j more a && follows j more b
  | While _ a => silent a
  | Call _ f es => negb (interner f) || pointed j more es
  | _ => true
  end.

Local Opaque AguaCheckerSourceProgram abiFuelM W U add X64Words.eqb invoke exec ld64.
Lemma quiet k c s : silent c = true -> Verified k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good; cbn [silent] in Good; cbn [Verified]; try exact I.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa s A)|].
    intros t _. exact (IHb t B).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact Good.
  - apply negb_true_iff in Good. rewrite Good. exact I.
Qed.
Lemma save_local k j more c s t :
  keeps j c = true -> Saved j more s ->
  step P (exec P k) c s = Ok (Normal,t) -> Saved j more t.
Proof.
  intros Keep Before Run. unfold keeps in Keep.
  apply andb_true_iff in Keep as [Control No].
  assert (NoWrite : ~ In j (AguaLBce.writes c)).
  { intro Member. assert (Hit : existsb (Nat.eqb j) (AguaLBce.writes c) = true).
    { apply existsb_exists. exists j. split; [exact Member|apply Nat.eqb_refl]. }
    rewrite Hit in No. discriminate. }
  pose proof (post_locals (@fsound_stepExec P k c s AguaLBce.empty Normal t Run
    (holds_empty s)) j NoWrite) as LocalEq.
  assert (FlagEq : Flag (heap t) = Flag (heap s)).
  { exact (step_control_preserved (W 1) stable P (exec P k) closed
      (exec_control_preserved _ _ _ _ closed) c s Normal t Control Run). }
  unfold Saved. rewrite LocalEq,FlagEq. exact Before.
Qed.
Lemma correct_value j more e s v :
  correct j more e = true -> evalE e s = Ok v -> v = addr more (locals s j).
Proof.
  destruct e as [w|x|op l r|a i|a i|a|a|cmp l r|data i|g|
    a tier i|a tier|source i|a tier i|a tier i high];
    cbn [correct]; try discriminate.
  - intros Check Run. apply andb_true_iff in Check as [Off Slot].
    apply negb_true_iff in Off. apply Nat.eqb_eq in Slot. subst x more.
    cbn [evalE] in Run. injection Run as Eq. symmetry. exact Eq.
  - destruct op; try discriminate. destruct l; try discriminate.
    destruct r; try discriminate. intros Check Run.
    apply andb_true_iff in Check as [Head One]. apply andb_true_iff in Head as [On Slot].
    apply X64Words.eqb_spec in One. apply Nat.eqb_eq in Slot. subst.
    cbn [evalE evalBin bind] in Run. injection Run as Eq. symmetry. exact Eq.
Qed.
Lemma pointed_value j more es s vs :
  pointed j more es = true -> evalArgs es s = Ok vs ->
  offset vs = addr more (locals s j).
Proof.
  destruct es as [|x [|y [|z [|q rest]]]]; try discriminate;
    intros Check Run; cbn [evalArgs] in Run.
  - destruct (evalE x s) as [u|err] eqn:X; cbn [bind] in Run; [|discriminate].
    destruct (evalE y s); cbn [bind] in Run; [|discriminate].
    injection Run as Eq. subst vs. exact (correct_value j more x s u Check X).
  - destruct (evalE x s); cbn [bind] in Run; [|discriminate].
    destruct (evalE y s) as [v|err] eqn:Y; cbn [bind] in Run; [|discriminate].
    destruct (evalE z s); cbn [bind] in Run; [|discriminate].
    injection Run as Eq. subst vs. exact (correct_value j more y s v Check Y).
Qed.
Lemma follow k j more c s :
  follows j more c = true -> Saved j more s -> Verified k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good At; cbn [follows] in Good; cbn [Verified]; try exact I.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa s A At)|].
    intros t Run. apply orb_true_iff in B as [Quiet|Later].
    + exact (quiet k b t Quiet).
    + apply andb_true_iff in Later as [Keep C].
      exact (IHb t C (save_local _ _ _ _ _ _ Keep At Run)).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A At) (IHb s B At)).
  - exact Good.
  - destruct (interner f) eqn:Called; [|exact I]. intros vs Args Off. try rewrite Called in Good.
    change (pointed j more args = true) in Good.
    rewrite (pointed_value _ _ _ _ _ Good Args). exact (At Off).
Qed.

(** A reusable bridge from entry obligations to the precise inserted
    row. The entry premise ranges only over reachable initialized frames. *)
Definition AtEntries input pins (pick : string -> bool) :=
  forall owner fd k args m, pick owner = true -> lookup P owner = Some fd ->
    site abiFuelM (loaded input pins) owner k (body fd) (State m (localsInit args)) ->
    Cursor m.
Definition Covers (pick : string -> bool) :=
  forall owner fd k s, pick owner = true -> lookup P owner = Some fd ->
    PoolSmall (heap s) -> Cursor (heap s) -> Verified k (body fd) s.
Definition Rest input pins m (pick : string -> bool) :=
  forall owner k outputs f name writer prefix args s replies t i o n,
    Pick m f i o n ->
    Place f name writer prefix -> allowed owner name = true ->
    handled owner = false -> pick owner = false ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call outputs name args) s ->
    evalArgs args s = Ok (List.app prefix [o;n]) ->
    invoke P (exec P k) name (List.app prefix [o;n]) s = Ok (replies,t) ->
    Inserted k f (heap s) writer prefix i o n ->
    LowOffset o n.
Lemma reached input pins pick :
  Covers pick -> AtEntries input pins pick ->
  forall owner k c s, site abiFuelM (loaded input pins) owner k c s ->
  pick owner = true -> Verified k c s.
Proof.
  intros Entry CursorAt owner k c s Path. unfold site in Path.
  induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Selected.
  - exact (Entry "check_a" fd abiFuelM (State (loaded input pins) (localsInit [W 0]))
      Selected Lookup (AguaLPendingSliceBypass.initial input pins)
      (CursorAt "check_a" fd abiFuelM [W 0] (loaded input pins) Selected Lookup
        (@Begin "check_a" abiFuelM [W 0] (loaded input pins) fd Lookup))).
  - exact (proj1 (IH Selected)).
  - exact (proj2 (IH Selected) mid Prefix).
  - destruct b; [exact (proj1 (IH Selected))|exact (proj2 (IH Selected))].
  - exact (quiet (Datatypes.S k) c s (IH Selected)).
  - exact (IH Selected).
  - pose proof (proj1 (AguaLPendingSliceOwners.reached _ _ _ _ _ _
      (AguaLPendingSliceBypass.initial input pins) Parent)) as Small.
    exact (Entry name fd k (State (heap s) (localsInit values)) Selected Lookup Small
      (CursorAt name fd k values (heap s) Selected Lookup
        (@Descend "check_a" abiFuelM [W 0] (loaded input pins)
          owner k outputs name args s values fd Parent Args Lookup))).
Qed.
Theorem reduce input pins m pick :
  Covers pick -> AtEntries input pins pick -> Rest input pins m pick ->
  Remaining input pins m.
Proof.
  intros Entry CursorAt Other owner k outputs f name writer prefix args s replies t i o n
    Row PlaceAt Allowed Open Path Args Run New.
  destruct (pick owner) eqn:Selected.
  - pose proof (reached _ _ _ Entry CursorAt _ _ _ _ Path Selected) as At.
    pose proof (front_id_ld64 _ _ _ _ (proj1 (proj2 (proj2 New)))) as Off.
    left. destruct PlaceAt; exact (At _ Args Off).
  - exact (Other _ _ _ _ _ _ _ _ _ _ _ _ _ _ Row PlaceAt Allowed Open Selected Path Args Run New).
Qed.
End AguaLPendingSliceCursor.
Print Assumptions AguaLPendingSliceCursor.closed AguaLPendingSliceCursor.save_local
  AguaLPendingSliceCursor.follow AguaLPendingSliceCursor.reached AguaLPendingSliceCursor.reduce.
