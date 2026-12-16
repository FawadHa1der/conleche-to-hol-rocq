(** Isolate the 25 arithmetic, parsing and ROM owners of ordinary
    cursor updates. A completed bracket restores the flag, whereas a
    partial path inside one cannot reach any selected cursor reader. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceLoads AguaLBceState AguaLInlineBody AguaLArenaMemory
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaWriteRecordValue
  AguaLProtectedControlCell AguaLProtectedArray AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceBypass
  AguaLPendingSliceOwners AguaLPendingSliceCursor AguaLPendingSliceFrontier
  AguaLPendingSliceBrackets AguaLPendingSliceApply AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaWriteRecordValue
  AguaLProtectedControlCell AguaLProtectedArray AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceBypass
  AguaLPendingSliceOwners AguaLPendingSliceCursor AguaLPendingSliceFrontier
  AguaLPendingSliceBrackets AguaLPendingSliceApply.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceWrites.
Local Notation P := AguaCheckerSourceProgram.
Definition writer name := existsb (String.eqb name)
  ["ls_put";"nat_add";"nat_dec";"nat_divmod";"nat_land";"nat_lor";
   "nat_mul";"nat_pow";"nat_pred_lit";"nat_shl";"nat_shr";"nat_sub";
   "nat_succ_lit";"nat_xor";"pls_arm";"pool_room";"pre_ls_put";
   "pre_nat_dec";"pre_str_put_esc";"rom_lit";"rom_put";"spn_ls";
   "stk_pool";"str_ls1";"str_put_esc"].
Definition isolated f := pi f || String.eqb f "scratch_reset" || helpers f ||
  String.eqb f "pool_copy0" || String.eqb f "pool_alloc0".
Definition phase f := negb (String.eqb f "check" || String.eqb f "check_b").
Definition dispatch f (args : list expr) :=
  (phase f && negb (isolated f)) || pi f || helpers f ||
  (String.eqb f "scratch_reset" && Nat.eqb (List.length args) 1).
Definition ordinary c :=
  controlSafeb (W 0) (fun _ => false) c &&
  controlSafeb (W 1) (fun _ => false) c &&
  arraySafeb 62 (fun _ => false) c.
Definition publish a i e :=
  match i,e with
  | Const w,Binary BAdd _ _ => Nat.eqb a 1 && X64Words.eqb w (W 0)
  | _,_ => false
  end.
Fixpoint safe owner c :=
  match c with
  | Seq a b | Ite _ a b => safe owner a && safe owner b
  | While _ a => safe owner a
  | Call _ f args => dispatch f args
  | St64 a i e => ordinary c || (writer owner && publish a i e)
  | _ => ordinary c
  end.
Fixpoint stays c :=
  match c with
  | Seq a b | Ite _ a b => stays a && stays b
  | While _ a => stays a
  | Call _ f _ => isolated f
  | _ => true
  end.
Definition good f c :=
  if isolated f then negb (entries f) && stays c else safe f c.
Definition required f c := negb (phase f) || good f c.
Definition checked (p : program) :=
  forallb (fun e => required (fst e) (body (snd e))) p.
Lemma check : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma flags : ControlClosed (W 1) helpers P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma found p : checked p = true -> forall f fd,
  lookup p f = Some fd -> required f (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd Find; [discriminate|].
  cbn [checked forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst f. injection Find as Eq. subst fd. exact Head.
  - exact (IH Tail f fd Find).
Qed.
Lemma phase_code f fd :
  lookup P f = Some fd -> phase f = true -> good f (body fd) = true.
Proof.
  intros Lookup Yes. pose proof (found _ check _ _ Lookup) as Code.
  unfold required in Code. rewrite Yes in Code. exact Code.
Qed.
Fixpoint accepted c :=
  match c with
  | Seq a b | Ite _ a b => accepted a && accepted b
  | While _ a => accepted a
  | Call _ f _ => phase f
  | _ => true
  end.
Definition tested (p : program) :=
  forallb (fun e => negb (phase (fst e)) || accepted (body (snd e))) p.
Lemma phases : tested P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma known p : tested p = true -> forall f fd,
  lookup p f = Some fd -> phase f = true -> accepted (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd Find Yes; [discriminate|].
  cbn [tested forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst f. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail f fd Find Yes).
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U X64Words.eqb add set64.
Lemma legal fuel initial owner k c s :
  site fuel initial owner k c s -> phase owner = true /\ accepted c = true.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - split; [reflexivity|exact (known _ phases _ _ Lookup eq_refl)].
  - destruct IH as [Yes Both]. cbn [accepted] in Both.
    apply andb_true_iff in Both as [A B]. exact (conj Yes A).
  - destruct IH as [Yes Both]. cbn [accepted] in Both.
    apply andb_true_iff in Both as [A B]. exact (conj Yes B).
  - destruct IH as [Yes Both]. cbn [accepted] in Both.
    apply andb_true_iff in Both as [A B]. split; [exact Yes|]. destruct b; assumption.
  - exact IH.
  - exact IH.
  - exact (conj (proj2 IH) (known _ phases _ _ Lookup (proj2 IH))).
Qed.
Lemma syntax fuel initial owner k c s :
  site fuel initial owner k c s -> good owner c = true.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - exact (phase_code _ _ Lookup eq_refl).
  - unfold good in IH |- *. destruct (isolated owner) eqn:Iso; try rewrite Iso in IH; cbn [safe stays] in IH |- *.
    + apply andb_true_iff in IH as [X Both]. apply andb_true_iff in Both as [A B].
      rewrite X,A. reflexivity.
    + exact (proj1 (proj1 (andb_true_iff _ _) IH)).
  - unfold good in IH |- *. destruct (isolated owner) eqn:Iso; try rewrite Iso in IH; cbn [safe stays] in IH |- *.
    + apply andb_true_iff in IH as [X Both]. apply andb_true_iff in Both as [A B].
      rewrite X,B. reflexivity.
    + exact (proj2 (proj1 (andb_true_iff _ _) IH)).
  - unfold good in IH |- *. destruct (isolated owner) eqn:Iso; try rewrite Iso in IH; cbn [safe stays] in IH |- *.
    + apply andb_true_iff in IH as [X Both]. apply andb_true_iff in Both as [A B].
      destruct b; rewrite X; [rewrite A|rewrite B];reflexivity.
    + apply andb_true_iff in IH as [A B]. destruct b; assumption.
  - unfold good in IH |- *. destruct (isolated owner) eqn:Iso; try rewrite Iso in IH; exact IH.
  - exact IH.
  - exact (phase_code _ _ Lookup (proj2 (legal _ _ _ _ _ _ Parent))).
Qed.
Lemma plain k c s r t :
  ordinary c = true -> exec P (Datatypes.S k) c s = Ok (r,t) ->
  Valid (heap s) -> Valid (heap t).
Proof.
  unfold ordinary. intros Safe Run Good.
  apply andb_true_iff in Safe as [Both Arr]. apply andb_true_iff in Both as [Top FlagOk].
  refine (AguaLPendingSliceFrontier.frame _ _ _ _ _ Good).
  - exact (exec_control_preserved (W 0) (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s r t Top Run).
  - exact (exec_control_preserved (W 1) (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s r t FlagOk Run).
  - unfold poolSavedTop,readWord.
    rewrite (exec_array_preserved 62 (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s r t Arr Run (tier0 62) eq_refl).
    reflexivity.
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma small owner k c s : At owner k c s -> PoolSmall (heap s).
Proof.
  intro Path. exact (proj1 (AguaLPendingSliceOwners.reached _ _ _ _ _ _
    (AguaLPendingSliceBypass.initial input pins) Path)).
Qed.
Definition Room :=
  forall owner k b d s x y,
    writer owner = true ->
    At owner (Datatypes.S k) (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
    evalE b s = Ok x -> evalE d s = Ok y ->
    Valid (heap s) -> Flag (heap s) = W 0 ->
    poolTier x = W 0 /\
    U (poolIndex x) + U y <= Z.of_nat (List.length (words (heap s) (tier0 0))).
Variable Capacity : Room.
Lemma commit owner k a i e s r t :
  safe owner (St64 a i e) = true ->
  At owner (Datatypes.S k) (St64 a i e) s ->
  exec P (Datatypes.S k) (St64 a i e) s = Ok (r,t) ->
  Valid (heap s) -> Valid (heap t).
Proof.
  intros Safe Path Run Old.
  cbn [safe] in Safe. apply orb_true_iff in Safe as [Simple|Change].
  { exact (plain _ _ _ _ _ Simple Run Old). }
  apply andb_true_iff in Change as [Allowed Update].
  destruct i as [w|x|op l d|z j|z j|z|z|cmp l d|data j|g|z tier j|z tier|source j|z tier j|z tier j high]; try discriminate Update.
  destruct e as [q|x|op b d|z j|z j|z|z|cmp l d|data j|g|z tier j|z tier|source j|z tier j|z tier j high]; try discriminate Update.
  destruct op; try discriminate Update. cbn [publish] in Update.
  apply andb_true_iff in Update as [Array Index]. apply Nat.eqb_eq in Array.
  apply X64Words.eqb_spec in Index. subst w a.
  pose proof (proj1 (small _ _ _ _ Path)) as Limit.
  rewrite exec_unroll in Run. cbn [step evalE bind] in Run.
  destruct (evalE b s) as [x|err] eqn:Base; cbn [bind] in Run; [|discriminate].
  destruct (evalE d s) as [y|err] eqn:Size; cbn [bind] in Run; [|discriminate].
  destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Inside;[|discriminate].
  injection Run as N Last. subst t.
  change (Valid (set64 (heap s) (tier0 1) (W 0) (add x y))).
  split.
  - intro Off. unfold Flag in Off. rewrite read_word_set64_index in Off by exact apart.
    destruct (Capacity owner k b d s x y Allowed Path Base Size Old Off) as [Low Bound].
    unfold poolTop. rewrite read_word_here by exact Inside.
    rewrite pool_slice_tier by lia. exact Low.
  - unfold poolSavedTop. rewrite read_word_set64_other by discriminate. exact (proj2 Old).
Qed.

Definition Prefix n :=
  forall c owner s r t, safe owner c = true ->
    At owner n c s -> Valid (heap s) -> exec P n c s = Ok (r,t) -> Valid (heap t).
Lemma call k owner outputs f args s values replies t :
  Prefix k -> dispatch f args = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid (heap s) -> Valid (heap t).
Proof.
  intros IH Select Path Args Run Good.
  unfold dispatch in Select. apply orb_true_iff in Select as [Main|Reset].
  - apply orb_true_iff in Main as [More|Helper].
    + apply orb_true_iff in More as [Plain|Wrapped].
      * apply andb_true_iff in Plain as [Yes Plain]. apply negb_true_iff in Plain.
        unfold invoke in Run. destruct (lookup P f) as [fd|] eqn:Lookup;[|discriminate].
        destruct (bind_ok Run) as [[r u] [Body Final]]. injection Final as Values End. subst t.
        pose proof (phase_code _ _ Lookup Yes) as Code. unfold good in Code. rewrite Plain in Code.
        exact (IH (body fd) f _ _ _ Code
          (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
      * exact (wrapper _ _ _ _ _ _ Wrapped Run (small _ _ _ _ Path) Good).
    + destruct (helper _ _ _ _ _ _ Helper Run) as [Top Saved].
      exact (AguaLPendingSliceFrontier.frame _ _ Top
        (call_control_preserved _ _ _ _ _ _ _ _ _ flags Helper Run) Saved Good).
  - apply andb_true_iff in Reset as [Name Count]. apply String.eqb_eq in Name. subst f.
    rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Count.
    destruct values as [|v [|extra rest]]; try discriminate Count.
    exact (AguaLPendingSliceFrontier.reset _ _ _ _ _ Run Good).
Qed.
Lemma next k : Prefix k -> Prefix (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Good Run;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (plain k code s r t Safe Run Good)
    end.
  - exact (commit owner k a j e s r t Safe Path Run Good).
  - apply andb_true_iff in Safe as [A B]. rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [One Rest]].
    assert (After : Valid (heap mid)).
    { apply (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) Good).
      rewrite exec_unroll. exact One. }
    destruct flag.
    + apply (IHd owner mid r t B (@Second _ _ _ _ _ _ _ _ _ _ Path One) After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t A Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Good). rewrite exec_unroll. exact Result.
  - rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Valid (heap mid)).
      { apply (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (call _ _ _ _ _ _ _ _ _ IH Safe Path Args Call Good).
Qed.
Lemma sound k : Prefix k.
Proof.
  induction k as [|k IH]; [intros c name s r t _ _ _ Run;discriminate|exact (next k IH)].
Qed.
Lemma outside owner k c s :
  At owner k c s -> isolated owner = false -> safe owner c = true.
Proof.
  intros Path Main. pose proof (syntax _ _ _ _ _ _ Path) as OkCode.
  unfold good in OkCode. rewrite Main in OkCode. exact OkCode.
Qed.
Lemma reached owner k c s :
  At owner k c s -> isolated owner = false -> Valid (heap s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH PrefixRun
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test PrefixRun
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Main.
  - exact (AguaLPendingSliceFrontier.initial input pins).
  - exact (IH Main).
  - pose proof (@First _ _ _ _ _ _ _ _ _ Parent) as Start.
    exact (sound (Datatypes.S k) c owner s Normal mid (outside _ _ _ _ Start Main)
      Start (IH Main) PrefixRun).
  - exact (IH Main).
  - exact (IH Main).
  - pose proof (@LoopBody _ _ _ _ _ _ _ _ _ Parent Test) as Start.
    exact (sound (Datatypes.S k) c owner s Normal mid (outside _ _ _ _ Start Main)
      Start (IH Main) PrefixRun).
  - apply IH. destruct (isolated owner) eqn:Inside; [|reflexivity].
    pose proof (syntax _ _ _ _ _ _ Parent) as Code.
    unfold good in Code. rewrite Inside in Code. apply andb_true_iff in Code as [_ Closed].
    change (isolated name = true) in Closed. rewrite Main in Closed. discriminate.
Qed.
Theorem targets : AtEntries input pins entries.
Proof.
  intros owner fd k args m Pick Find Path.
  assert (Outside : isolated owner = false).
  { pose proof (phase_code _ _ Find (proj1 (legal _ _ _ _ _ _ Path))) as Code. unfold good in Code.
    destruct (isolated owner) eqn:Iso;[|reflexivity]. try rewrite Iso in Code. rewrite Pick in Code. discriminate. }
  exact (proj1 (reached _ _ _ _ Path Outside)).
Qed.
End Actual.
End AguaLPendingSliceWrites.
Print Assumptions AguaLPendingSliceWrites.check AguaLPendingSliceWrites.commit
  AguaLPendingSliceWrites.call AguaLPendingSliceWrites.sound
  AguaLPendingSliceWrites.reached AguaLPendingSliceWrites.targets.
