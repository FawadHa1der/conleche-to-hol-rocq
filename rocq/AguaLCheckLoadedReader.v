(** Exact initial calls of the generated 13-local rom_name reader. The
    continuation after its recursive call contains the inlined byte,
    string and copy operations, and is kept verbatim. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLProgramRun
  AguaLCheckModeProgram AguaLCheckLoadedCapacity AguaLCheckLoadedPresize
  AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLPresizeFrame
  AguaCheckerInlinedData AguaCheckerInlinedPart045 AguaCheckerInlinedProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLProgramRun
  AguaLCheckModeProgram AguaLCheckLoadedCapacity AguaLCheckLoadedPresize
  AguaLCheckLoadedIntern AguaLCheckLoadedNames AguaLPresizeFrame.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedReader.

Definition parentArgs := [Binary BAdd (Var 0) (Const (W 1))].
Definition readerTag := Compare Eq (Var 1) (Const (W 0)).
Definition afterAnonymous :=
  match body AguaCheckerInlinedFn1456 with
  | Seq _ (Seq (Ite _ (Seq _ tail) _) _) => tail
  | _ => Skip end.
Definition afterParent :=
  match body AguaCheckerInlinedFn1456 with
  | Seq _ (Seq _ (Seq _ tail)) => tail
  | _ => Skip end.
Definition anonymousBranch := Seq (Call [2%nat] "intern_nanon" []) afterAnonymous.
Definition parentBranch := Seq (Call [2%nat;3%nat] "rom_name" parentArgs) afterParent.

Lemma reader_lookup :
  lookup AguaCheckerInlinedProgram "rom_name" = Some AguaCheckerInlinedFn1456.
Proof. reflexivity. Qed.
Lemma reader_body :
  body AguaCheckerInlinedFn1456 = Seq (Assign 1 (Ld8 244 (Var 0)))
    (Seq (Ite readerTag anonymousBranch Skip) parentBranch).
Proof. reflexivity. Qed.
Lemma anonymous_tail :
  afterAnonymous = Seq (Ite (Compare Ule (Const (W 4294967296)) (Var 2))
    (Stop (Const (W 0))) Skip)
    (Return [Var 2; Binary BAdd (Var 0) (Const (W 1))]).
Proof. reflexivity. Qed.

Definition tagged m start tag := setLoc (State m (localsInit [start])) 1 tag.
Definition anonymousReturn start (r : result (list word * mem)) :=
  match r with
  | Error e => Error e
  | Ok (values,m') =>
      let h := hd (W 0) values in
      if evalCmp Ule (W 4294967296) h then Error (Aborted (W 0))
      else Ok ([h; add start (W 1)],m')
  end.

Local Opaque AguaCheckerInlinedProgram AguaCheckerInlinedFn1456
  afterAnonymous afterParent U W add eqb ld8.
Lemma after_anon k m start tag r :
  bodyResult (resume AguaCheckerInlinedProgram k [2%nat] afterAnonymous
    (tagged m start tag) r) = anonymousReturn start r.
Proof.
  rewrite anonymous_tail.
  destruct r as [[values m']|e]; [|reflexivity].
  cbn [anonymousReturn resume step evalC evalE bind].
  change (locals (setLocs (State m' (locals (tagged m start tag))) [2%nat] values) 2%nat)
    with (hd (W 0) values).
  destruct (evalCmp Ule (W 4294967296) (hd (W 0) values)); reflexivity.
Qed.

Lemma anon_branch k m start tag :
  step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k)
    anonymousBranch (tagged m start tag) =
  resume AguaCheckerInlinedProgram k [2%nat] afterAnonymous (tagged m start tag)
    (run AguaCheckerInlinedProgram k "intern_nanon" [] m).
Proof.
  exact (call_resume AguaCheckerInlinedProgram k [2%nat] "intern_nanon" []
    afterAnonymous (tagged m start tag) [] eq_refl).
Qed.

Lemma parent_branch k m start tag :
  step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k)
    parentBranch (tagged m start tag) =
  resume AguaCheckerInlinedProgram k [2%nat;3%nat] afterParent (tagged m start tag)
    (oneName k (add start (W 1)) m).
Proof.
  exact (call_resume AguaCheckerInlinedProgram k [2%nat;3%nat] "rom_name" parentArgs
    afterParent (tagged m start tag) [add start (W 1)] eq_refl).
Qed.

(** All paths through the anonymous arm either return or fail. In
    particular an empty interner result uses the original hd default. *)
Lemma anon_signals k m start tag r :
  match resume AguaCheckerInlinedProgram k [2%nat] afterAnonymous (tagged m start tag) r with
  | Ok (Normal,_) => False
  | _ => True
  end.
Proof.
  rewrite anonymous_tail.
  destruct r as [[values m']|e]; [|exact I].
  cbn [resume step evalC evalE bind].
  change (locals (setLocs (State m' (locals (tagged m start tag))) [2%nat] values) 2%nat)
    with (hd (W 0) values).
  destruct (evalCmp Ule (W 4294967296) (hd (W 0) values)); exact I.
Qed.

Local Opaque anonymousBranch parentBranch.
Definition readBranch k m start tag :=
  if eqb tag (W 0) then
    anonymousReturn start (run AguaCheckerInlinedProgram k "intern_nanon" [] m)
  else
    bodyResult (resume AguaCheckerInlinedProgram k [2%nat;3%nat] afterParent
      (tagged m start tag) (oneName k (add start (W 1)) m)).

Theorem one_name_step k m start :
  oneName (Datatypes.S k) start m =
    bind (ld8 m 244 start) (readBranch k m start).
Proof.
  unfold oneName. rewrite (@run_lookup _ _ _ _ _ _ reader_lookup), reader_body, exec_unroll.
  cbn [step bind evalE heap].
  change (locals (State m (localsInit [start])) 0%nat) with start.
  destruct (ld8 m 244 start) as [tag|e]; [|reflexivity].
  cbn [bind]. fold (tagged m start tag). cbn [bind step readerTag evalC evalE evalCmp].
  change (locals (tagged m start tag) 1%nat) with tag.
  unfold readBranch. destruct (eqb tag (W 0)); cbn [step bind].
  - rewrite anon_branch.
    pose proof (anon_signals k m start tag
      (run AguaCheckerInlinedProgram k "intern_nanon" [] m)) as Signals.
    rewrite <- (after_anon k m start tag).
    destruct (resume AguaCheckerInlinedProgram k [2%nat] afterAnonymous
      (tagged m start tag) (run AguaCheckerInlinedProgram k "intern_nanon" [] m))
      as [[sig t]|e]; [destruct sig; [contradiction|reflexivity|reflexivity]|reflexivity].
  - rewrite parent_branch. reflexivity.
Qed.

Lemma presized_pins input pins : bytes (presized input pins) 244 = pins.
Proof. rewrite (header_bytes (presized_frame input pins)). reflexivity. Qed.

Lemma pin_prefix : exists rest, AguaCheckerInlinedData0001 = B 1 :: B 0 :: rest.
Proof. eexists. reflexivity. Qed.

Local Transparent ld8 U W add eqb.
Local Opaque presized AguaCheckerInlinedData0001.
Theorem first_two_tags input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  ld8 (presized input pins) 244 (W 0) = Ok (W 1) /\
  ld8 (presized input pins) 244 (W 1) = Ok (W 0).
Proof.
  intro Match. unfold ld8. rewrite presized_pins, Match.
  destruct pin_prefix as [rest E]. rewrite E. split; reflexivity.
Qed.

Theorem first_reader_calls input pins extra k :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  let m := presized input pins in
  oneName (Datatypes.S (Datatypes.S k)) (W 0) m =
    bodyResult (resume AguaCheckerInlinedProgram (Datatypes.S k)
      [2%nat;3%nat] afterParent (tagged m (W 0) (W 1))
      (anonymousReturn (W 1) (run AguaCheckerInlinedProgram k "intern_nanon" [] m))).
Proof.
  intros Match m.
  destruct (first_two_tags input pins extra Match) as [First Second]. fold m in First, Second.
  rewrite one_name_step, First.
  change (bodyResult (resume AguaCheckerInlinedProgram (Datatypes.S k)
    [2%nat;3%nat] afterParent (tagged m (W 0) (W 1))
    (oneName (Datatypes.S k) (W 1) m)) =
    bodyResult (resume AguaCheckerInlinedProgram (Datatypes.S k)
      [2%nat;3%nat] afterParent (tagged m (W 0) (W 1))
      (anonymousReturn (W 1) (run AguaCheckerInlinedProgram k "intern_nanon" [] m)))).
  rewrite one_name_step, Second. reflexivity.
Qed.

(** Each successful recursive step consumes exactly one unit of traversal
    depth. The sibling rom_name call can independently require more. *)
Theorem walk_depth k start count base m cursor final :
  walkNames k start count base m = Ok (cursor,final) -> U count < Z.of_nat k.
Proof.
  revert start count base m. induction k as [|n IH]; intros start count base m.
  - discriminate.
  - cbn [walkNames]. destruct (eqb count (W 0)) eqn:E.
    + apply eqb_spec in E. subst count. change (U (W 0)) with 0. lia.
    + destruct (oneName n start m) as [[values m']|e]; [|discriminate].
      destruct (bound base (words m' (tier0 128))); [|discriminate].
      intro Rest. apply IH in Rest.
      assert (Nonzero : U count <> 0).
      { intro Zero. apply eqb_false in E. apply E. apply U_injective. exact Zero. }
      pose proof (U_range count) as Range.
      rewrite sub_unsigned in Rest. change (U (W 1)) with 1 in Rest.
      rewrite Z.mod_small in Rest by lia. lia.
Qed.

Corollary first_traversal_depth input pins k values final :
  firstTraversal input pins k = Ok (values,final) -> (51 < k)%nat.
Proof.
  unfold firstTraversal. rewrite run_names.
  destruct (walkNames k (W 0) (W 51) (W 1) (presized input pins))
    as [[cursor m]|e] eqn:Walk; [|discriminate].
  apply walk_depth in Walk. change (U (W 51)) with 51 in Walk. lia.
Qed.

Definition firstReaderResult input pins k :=
  let m := presized input pins in
  bodyResult (resume AguaCheckerInlinedProgram (Datatypes.S k)
    [2%nat;3%nat] afterParent (tagged m (W 0) (W 1))
    (anonymousReturn (W 1) (run AguaCheckerInlinedProgram k "intern_nanon" [] m))).

Theorem traversal_first_reader input pins extra k :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  firstTraversal input pins (Datatypes.S (Datatypes.S (Datatypes.S k))) =
  match firstReaderResult input pins k with
  | Error e => Error e
  | Ok (values,m') =>
      if bound (W 1) (words m' (tier0 128)) then
        singleton (walkNames (Datatypes.S (Datatypes.S k))
          (nameCursor values) (W 50) (W 2) (vectorStore m' (W 1) values))
      else Error OutOfBounds
  end.
Proof.
  intro Match. unfold firstTraversal. rewrite run_names.
  pose proof (first_reader_calls input pins extra k Match) as First.
  change (oneName (Datatypes.S (Datatypes.S k)) (W 0) (presized input pins) =
    firstReaderResult input pins k) in First.
  unfold walkNames at 1. fold walkNames.
  rewrite First.
  destruct (firstReaderResult input pins k) as [[values m']|e]; [|reflexivity].
  destruct (bound (W 1) (words m' (tier0 128))); reflexivity.
Qed.

End AguaLCheckLoadedReader.
Print Assumptions AguaLCheckLoadedReader.one_name_step.
Print Assumptions AguaLCheckLoadedReader.first_reader_calls.
Print Assumptions AguaLCheckLoadedReader.first_traversal_depth.
Print Assumptions AguaLCheckLoadedReader.traversal_first_reader.
