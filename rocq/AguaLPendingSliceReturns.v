(** Check the first result at every return, including exits from the
    list parser's unbounded loop. At a return we allow only zero or
    a local loaded from CTL[0] and never overwritten in the suffix.
    Falling off the end also yields a zero first result under setLocs. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBce AguaLBceFacts
  AguaLBceLoads AguaLBcePostContract AguaLBcePost AguaLProtectedControlCell
  AguaLArenaPool AguaLFrontIdGet AguaLPendingSliceCursor AguaLPendingSliceDirect AguaCheckerSourceProgram
  AguaCheckerSourcePart029 AguaCheckerSourcePart033 AguaCheckerSourcePart041
  AguaCheckerSourcePart048 AguaCheckerSourcePart055 AguaCheckerSourcePart056.
Import ListNotations X64Words AguaL AguaLStage AguaLBceFacts
  AguaLBceLoads AguaLBcePostContract AguaLBcePost AguaLProtectedControlCell
  AguaLArenaPool AguaLFrontIdGet AguaLPendingSliceCursor AguaLPendingSliceDirect.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceReturns.
Local Notation P := AguaCheckerSourceProgram.
Definition accepts j (es : list expr) :=
  match es with
  | [] => true
  | Var x :: _ => Nat.eqb x j
  | Const x :: _ => X64Words.eqb x (W 0)
  | _ => false
  end.
Fixpoint reports j c :=
  match c with
  | Seq a b | Ite _ a b => reports j a && reports j b
  | While _ a => reports j a
  | Return es => accepts j es
  | _ => true
  end.
Definition recorded j c :=
  reports j c && negb (existsb (Nat.eqb j) (AguaLBce.writes c)).
Inductive Reads : stmt -> Prop :=
| First j tail : recorded j tail = true -> Reads (Seq (load j) tail)
| Guard cond value tail : Reads tail ->
    Reads (Seq (Ite cond (Stop value) Skip) tail).
Definition source name := existsb (String.eqb name)
  ["pool_room";"nat_divmod";"nat_dec";"pre_nat_dec";"str_put_esc";"pre_str_put_esc";
   "ls_put";"pre_ls_put"].
Definition protected name := source name || existsb (String.eqb name)
  ["add_carry";"byte_in";"dec_chunk";"div_add";"div_shl1";"div_step";"div_sub";
   "esc_one";"esc_sur";"hex3";"hex4";"hex_val";"level_get";"lsp_find";"nat_limb";
   "nat_mad";"nat_trim";"num_end";"pre_byte_in";"pre_dec_chunk";"pre_esc_one";
   "pre_esc_sur";"pre_hex3";"pre_hex4";"pre_num_end";"pre_read_nat";"pre_skip_digits";
   "read_nat";"skip_digits";"sub_borrow";"utf8_put"].
Lemma protect : ControlClosed (W 1) protected P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma pinned name fd : source name = true -> lookup P name = Some fd -> Reads (body fd).
Proof.
  intros Select Find. unfold source in Select.
  apply existsb_exists in Select as [f [Names Same]]. apply String.eqb_eq in Same. subst name.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names]; try contradiction.
  - change (Some AguaCheckerSourceFn1315 = Some fd) in Find. injection Find as Eq. subst fd.
    apply (First 1). reflexivity.
  - change (Some AguaCheckerSourceFn1065 = Some fd) in Find. injection Find as Eq. subst fd.
    apply (First 4). reflexivity.
  - change (Some AguaCheckerSourceFn1062 = Some fd) in Find. injection Find as Eq. subst fd.
    apply (First 2). reflexivity.
  - change (Some AguaCheckerSourceFn1775 = Some fd) in Find. injection Find as Eq. subst fd.
    apply (First 2). reflexivity.
  - change (Some AguaCheckerSourceFn1551 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Guard. apply Guard. apply (First 2). reflexivity.
  - change (Some AguaCheckerSourceFn1811 = Some fd) in Find. injection Find as Eq. subst fd.
    apply Guard. apply Guard. apply (First 2). reflexivity.
  - change (Some AguaCheckerSourceFn0959 = Some fd) in Find. injection Find as Eq. subst fd.
    apply (First 2). reflexivity.
  - change (Some AguaCheckerSourceFn1771 = Some fd) in Find. injection Find as Eq. subst fd.
    apply (First 2). reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram W U X64Words.eqb exec ld64 bound.
Definition Low vs := poolTier (hd (W 0) vs) = W 0.
Lemma returned j es s vs : accepts j es = true -> poolTier (locals s j) = W 0 ->
  evalArgs es s = Ok vs -> Low vs.
Proof.
  destruct es as [|e rest].
  - intros _ _ Run. cbn [evalArgs] in Run. injection Run as Eq. subst vs. exact pool_zero_tier.
  - destruct e; cbn [accepts]; intro Check; try discriminate Check.
    + intros Tier Run. apply X64Words.eqb_spec in Check. subst.
      cbn [evalArgs evalE bind] in Run. destruct (evalArgs rest s); cbn [bind] in Run; [|discriminate].
      injection Run as Eq. subst vs. exact pool_zero_tier.
    + intros Tier Run. apply Nat.eqb_eq in Check. subst.
      cbn [evalArgs evalE bind] in Run. destruct (evalArgs rest s); cbn [bind] in Run; [|discriminate].
      injection Run as Eq. subst vs. exact Tier.
Qed.
Lemma kept k c s t j : ~ In j (AguaLBce.writes c) ->
  poolTier (locals s j) = W 0 -> step P (exec P k) c s = Ok (Normal,t) ->
  poolTier (locals t j) = W 0.
Proof.
  intros No Tier Run. rewrite (post_locals
    (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) j No).
  exact Tier.
Qed.
Definition Sound (run : stmt -> state -> result (signal * state)) j c :=
  forall s vs t, reports j c = true -> ~ In j (AguaLBce.writes c) ->
    poolTier (locals s j) = W 0 -> run c s = Ok (Returned vs,t) -> Low vs.
Local Ltac ordinary Run :=
  repeat lazymatch type of Run with
  | bind _ _ = _ =>
      let Next := fresh "Next" in
      destruct (bind_ok Run) as [? [_ Next]]; clear Run; rename Next into Run; cbn [bind] in Run
  | (if ?test then _ else _) = _ => destruct test
  end; discriminate Run.
Lemma next k j :
  (forall c, Sound (exec P k) j c) ->
  forall c, Sound (step P (exec P k)) j c.
Proof.
  intro Rec. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a tier i e|d i src r n|d i src r n|x src i e classes|a tier i e];
    intros s vs t Good No Tier Run; cbn [reports] in Good;
    cbn [AguaLBce.writes] in No; cbn [step] in Run; try solve [ordinary Run].
  - apply andb_true_iff in Good as [A B].
    destruct (bind_ok Run) as [[sig mid] [One Two]]. destruct sig.
    + exact (IHb mid vs t B (@outside_right nat j (AguaLBce.writes a) (AguaLBce.writes b) No)
        (kept k a s mid j (@outside_left nat j (AguaLBce.writes a) (AguaLBce.writes b) No) Tier One) Two).
    + discriminate.
    + injection Two as Eq End. subst. exact (IHa _ _ _ A (@outside_left nat j (AguaLBce.writes a) (AguaLBce.writes b) No) Tier One).
  - apply andb_true_iff in Good as [A B].
    destruct (bind_ok Run) as [bval [_ Branch]]. destruct bval.
    + exact (IHa _ _ _ A (@outside_left nat j (AguaLBce.writes a) (AguaLBce.writes b) No) Tier Branch).
    + exact (IHb _ _ _ B (@outside_right nat j (AguaLBce.writes a) (AguaLBce.writes b) No) Tier Branch).
  - destruct (bind_ok Run) as [bval [_ After]]. destruct bval; [|discriminate].
    destruct (bind_ok After) as [[sig mid] [Body Tail]]. destruct sig.
    + exact (Rec (While cond a) mid vs t Good No (kept k a s mid j No Tier Body) Tail).
    + discriminate.
    + injection Tail as Eq End. subst. exact (IH _ _ _ Good No Tier Body).
  - destruct (bind_ok Run) as [replies [Args Done]].
    injection Done as Eq End. subst. exact (returned _ _ _ _ Good Tier Args).
  - destruct (bind_ok Run) as [values [_ Rest]].
    destruct (bind_ok Rest) as [[out mid] [_ Done]]. discriminate.
Qed.
Theorem sound k j : forall c, Sound (exec P k) j c.
Proof.
  induction k as [|k IH]; intros c s vs t Good No Tier Run.
  - rewrite exec_zero in Run. discriminate.
  - rewrite exec_unroll in Run. exact (next k j IH c s vs t Good No Tier Run).
Qed.
Lemma from_code k c s sig t : Reads c -> Cursor (heap s) ->
  Flag (heap s) = W 0 -> step P (exec P k) c s = Ok (sig,t) -> Low (retVal sig).
Proof.
  intro Code. revert s. induction Code as [j tail Check|cond value tail Code IH];
    intros s Cur Off Run.
  - cbn [step] in Run. destruct (bind_ok Run) as [[r mid] [Read Tail]].
    assert (Pair : r = Normal /\ mid = setLoc s j (poolTop (heap s))).
    { cbn [load step evalE bind] in Read.
      destruct (ld64 (heap s) (tier0 1) (W 0)) as [v|err] eqn:Got; cbn [bind] in Read;
        [|discriminate].
      pose proof (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Got) as Eq.
      change (poolTop (heap s) = v) in Eq. subst v.
      injection Read as Signal Last. subst r mid. split; reflexivity. }
    destruct Pair as [-> ->]. cbn [bind] in Tail. destruct sig as [| |vs]; [exact pool_zero_tier|exact pool_zero_tier|].
    unfold recorded in Check. apply andb_true_iff in Check as [Report No].
    assert (Outside : ~ In j (AguaLBce.writes tail)).
    { intro Hit. assert (InList : existsb (Nat.eqb j) (AguaLBce.writes tail) = true).
      { apply existsb_exists. exists j. split; [exact Hit|apply Nat.eqb_refl]. }
      rewrite InList in No. discriminate. }
    change (step P (exec P k) tail (setLoc s j (poolTop (heap s))) = Ok (Returned vs,t)) in Tail.
    rewrite <- exec_unroll in Tail.
    apply (sound (Datatypes.S k) j tail (setLoc s j (poolTop (heap s))) vs t Report Outside);
      [|exact Tail].
    cbn [locals setLoc]. rewrite Nat.eqb_refl. exact (Cur Off).
  - cbn [step] in Run. destruct (evalC cond s) as [[|]|err]; cbn [bind] in Run;
      [|exact (IH _ Cur Off Run)|discriminate].
    destruct (evalE value s); cbn [bind] in Run; discriminate.
Qed.
Theorem returned_low k name args s vs t :
  source name = true -> Cursor (heap s) ->
  invoke P (exec P k) name args s = Ok (vs,t) ->
  Flag (heap t) = W 0 -> Low vs.
Proof.
  intros Chosen Cur Run Off.
  assert (Allowed : protected name = true) by (unfold protected; rewrite Chosen; reflexivity).
  assert (Same : Flag (heap t) = Flag (heap s)).
  { exact (call_control_preserved _ _ P k _ _ _ _ _ protect Allowed Run). }
  rewrite Same in Off.
  destruct (lookup P name) as [fd|] eqn:Find.
  - destruct (@invoke_body _ _ _ _ _ _ _ _ Find Run) as (sig & last & Body & Replies & _).
    rewrite Replies. destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
    rewrite exec_unroll in Body.
    exact (from_code k _ (State (heap s) (localsInit args)) sig last (pinned _ _ Chosen Find) Cur Off Body).
  - unfold invoke in Run. rewrite Find in Run. discriminate.
Qed.
End AguaLPendingSliceReturns.
Print Assumptions AguaLPendingSliceReturns.protect AguaLPendingSliceReturns.pinned
  AguaLPendingSliceReturns.sound AguaLPendingSliceReturns.returned_low.
