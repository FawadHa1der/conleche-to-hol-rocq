(** Apply all nineteen physical push proofs to actual calls from each of
    the three decoders. The sole extra installation premise is Resources
    on entry to the named block guard. No decoder postcondition, extra
    pool assumption at a recursive call, construction history or child
    denotation is needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLArenaHandle AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLPendingPinRecord AguaLPendingPinWrites AguaLPendingPinSimple
  AguaLPendingPinColumns AguaLPendingPinFvar AguaLPendingPinExpression
  AguaLPendingPinSlices AguaLPendingPinTargets AguaLPendingPinResources
  AguaLPendingLqPath AguaLPendingPinEffects AguaLPendingGraphCanon
  AguaLPendingGraphPath AguaLPendingGraphBefore AguaLPendingGraphDispatch
  AguaLPendingPinResidual AguaLPendingPinNamesLevels AguaLPendingPinChildren
  AguaLPendingRomTrees AguaLPendingRomLevelChildren AguaLPendingRomLevelPath
  AguaLPendingRomWalk AguaLPendingRomProbes AguaLPendingRomSlices
  AguaLArenaNameLevelInvariant AguaLHoistEffects AguaLHoistFrame
  AguaLPendingPinGuard AguaLErecCiWrites
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLArenaHandle AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLPendingPinRecord AguaLPendingPinWrites AguaLPendingPinSimple
  AguaLPendingPinColumns AguaLPendingPinFvar AguaLPendingPinExpression
  AguaLPendingPinSlices AguaLPendingPinTargets AguaLPendingPinResources
  AguaLPendingLqPath AguaLPendingPinResidual AguaLPendingRomProbes
  AguaLPendingRomSlices AguaLArenaNameLevelInvariant AguaLHoistEffects AguaLHoistFrame
  AguaLPendingPinGuard AguaLErecCiWrites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomInstall.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Module C := AguaLPendingGraphCanon.
Module B := AguaLPendingGraphBefore.
Module D := AguaLPendingGraphDispatch.

Section Root.
Variable root : string.
Variable actual : list word.
Variable fuel : nat.
Variable initial : mem.
Hypothesis Root : Decoder root.
Hypothesis Start : AguaLPendingRomLevelPath.Guard root initial actual.
Local Notation site := (Reach root fuel actual initial).

Lemma names_levels owner k outputs c args s tail replies t y :
  constructorKind c = NameKind \/ constructorKind c = LevelKind ->
  site owner (Datatypes.S k) (Call outputs (procedure c) args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) (procedure c) (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target c y (heap t).
Proof.
  intros Kind Path Args Run Obs Off.
  pose proof (AguaLPendingRomLevelChildren.children root fuel actual initial owner k
    outputs c args s tail y Start Path Args Obs) as Given.
  destruct c; try solve [destruct Kind as [Wrong|Wrong]; discriminate Wrong].
  - exact (zero_target root fuel actual initial _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
  - exact (succ_target root fuel actual initial _ _ _ _ _ _ _ _ _ Path Args Run Obs Off Given).
  - exact (binary_target false root fuel actual initial _ _ _ _ _ _ _ _ _ Path Args Run Obs Off Given).
  - exact (binary_target true root fuel actual initial _ _ _ _ _ _ _ _ _ Path Args Run Obs Off Given).
  - exact (param_target root fuel actual initial _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
  - exact (C.anonymous root fuel actual initial _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
  - exact (string_target root fuel actual initial _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
  - exact (C.number root fuel actual initial _ _ _ _ _ _ _ _ _ Path Args Run Obs Off).
Qed.

Lemma need owner k outputs c args s tail replies t y :
  site owner (Datatypes.S k) (Call outputs (procedure c) args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) (procedure c) (W 0 :: tail) s = Ok (replies,t) ->
  Resources (heap s) -> Observed y (heap s) -> Closed y ->
  Need c y (heap s) tail (heap t).
Proof.
  intros Path Args Run Live Obs Off.
  unfold Need. destruct (constructorKind c) eqn:Kind.
  - intro E. subst c. exact (lit_push_bound root fuel actual initial _ _ _ _ _ _ Root Path Args Live).
  - split.
    + destruct (cases c CStr) as [Same|Different].
      * subst c. exact (AguaLPendingPinNamesLevels.str_bound _ _ _ _ _ Run
          (nstr_push_bound root fuel actual initial _ _ _ _ _ _ Root Path Args Live)
          (proj1 (proj2 Live))).
      * destruct c; first [exact I|discriminate|contradiction].
    + exact (names_levels _ _ _ c _ _ _ _ _ y (or_introl Kind) Path Args Run Obs Off).
  - split.
    + destruct c; first [exact I|discriminate].
    + exact (names_levels _ _ _ c _ _ _ _ _ y (or_intror Kind) Path Args Run Obs Off).
  - assert (Same : c = CLevels) by (destruct c; first [reflexivity|discriminate]).
    subst c. exact (ls_push_bound root fuel actual initial _ _ _ _ _ _ Root Path Args Live).
Qed.

Lemma targets owner k outputs c args s tail replies t y :
  site owner (Datatypes.S k) (Call outputs (procedure c) args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) (procedure c) (W 0 :: tail) s = Ok (replies,t) ->
  Resources (heap s) -> Observed y (heap s) -> Closed y ->
  Bound c (heap t) /\ Target c y (heap t).
Proof.
  intros Path Args Run Live Obs Off.
  pose proof (need _ _ _ c _ _ _ _ _ y Path Args Run Live Obs Off) as Here.
  pose proof (AguaLPendingPinPushes.frame c _ _ _ _ _ Run) as F.
  destruct Live as [_ [_ [Lit Lists]]]. destruct Obs as [_ [Us Expr]].
  unfold Need in Here. destruct (constructorKind c) eqn:Kind.
  - pose proof (AguaLPendingPinWrites.actual c _ _ _ _ _ (AguaLPendingPinResidual.writes c (or_introl Kind)) Run) as Add.
    split.
    + destruct (cases c CLit) as [Same|Different].
      * subst c. exact (lit_bound _ _ _ F Add (Here eq_refl) Lit).
      * destruct c; first [exact I|discriminate|contradiction].
    + unfold Target. rewrite Kind. exact (expression _ _ _ _ _ F Add Expr).
  - exact Here.
  - exact Here.
  - assert (Same : c = CLevels) by (destruct c; first [reflexivity|discriminate]).
    subst c. pose proof (AguaLPendingPinWrites.actual CLevels _ _ _ _ _ ls_push Run) as Add.
    split; [exact (ls_bound _ _ _ F Add Here Lists)|].
    exact (level_lists _ _ _ _ F Add Us).
Qed.

Lemma leaves x : AguaLPendingRomWalk.Leaves root actual x fuel initial.
Proof.
  intros owner k outputs f args s tail replies t Member Path Args Run
    [Live (y & Before & Off & Grow)].
  destruct (covers _ Member) as [c Same]. subst f.
  pose proof (AguaLPendingPinPushes.frame c _ _ _ _ _ Run) as F.
  destruct (targets _ _ _ c _ _ _ _ _ y Path Args Run Live Before Off) as [Size T].
  split; [exact (resources _ _ _ F Live Size)|].
  destruct (AguaLPendingPinTargets.insert _ _ _ _ F Before Off T) as (z & After & New & More).
  exists z. exact (conj After (conj New (AguaLPendingGraphState.trans x y z Grow More))).
Qed.
End Root.

Theorem decoder x name k args s replies t :
  Decoder name ->
  invoke P (exec P k) name args s = Ok (replies,t) ->
  Current x (heap s) -> Current x (heap t).
Proof.
  intros Allowed Run Here.
  assert (Ready : AguaLPendingRomTrees.Live (heap s)).
  { destruct Here as [_ (y & [Both _] & _)]. exists (lg y).
    exact (conj (invariant_graph _ _ _ Both) (invariant_levels _ _ _ Both)). }
  pose proof (AguaLPendingRomLevelChildren.initial name (heap s) args Allowed Ready) as Start.
  exact (AguaLPendingRomWalk.reader name args x k s replies t (ordinary_decoder _ Allowed)
    Here (leaves name args k (heap s) Allowed Start x) Run).
Qed.

Theorem named_rom x k s replies t :
  invoke P (exec P k) "rom_and_pin" [] s = Ok (replies,t) ->
  Current x (heap s) -> Current x (heap t).
Proof.
  intros Run Here.
  refine (AguaLPendingGraphPath.call D.rom (Current x) "rom_and_pin" k [] (heap s)
    D.rom_checked (AguaLPendingPinEffects.high x) _ _ s replies t eq_refl eq_refl Here Run).
  - intros u test Active Eq Bad. discriminate Bad.
  - intros owner n outputs f es u vs ws v Allowed Path Args Call Before.
    change (existsb (String.eqb f) ["rom_name";"rom_level";"rom_expr"] = true) in Allowed.
    apply existsb_exists in Allowed as (g & InList & Eq).
    apply String.eqb_eq in Eq. subst g.
    refine (decoder _ _ _ _ _ _ _ _ Call Before).
    destruct InList as [A|[A|[A|[]]]]; subst f.
    + left. reflexivity.
    + right. left. reflexivity.
    + right. right. reflexivity.
Qed.

Lemma frame x name k args s replies t :
  B.safe name = true ->
  invoke P (exec P k) name args s = Ok (replies,t) ->
  Current x (heap s) -> Current x (heap t).
Proof.
  intros Yes Run.
  exact (AguaLPendingPinEffects.high x _ _
    (proj2 (hoist_invoke_frame B.safe P name k args s replies t
      (hoist_program_closed _ _ B.checked) Yes Run))).
Qed.

(** Preserve the pool facts across canonical comparison too. Neither
    push kind introduces any new reference to a pool slice. *)
Theorem compare x k args s replies t :
  invoke P (exec P k) "canon_eq_list" args s = Ok (replies,t) ->
  Current x (heap s) -> Current x (heap t).
Proof.
  intros Run Here.
  refine (AguaLPendingGraphPath.call C.canon (Current x) "canon_eq_list" k args (heap s)
    C.canon_checked (AguaLPendingPinEffects.high x) (AguaLPendingPinEffects.impossible x)
    _ s replies t eq_refl eq_refl Here Run).
  intros owner n outputs f es u vs ws v Allowed Path Args Call [Live Before].
  split.
  - change ((String.eqb f "nanon_push" || String.eqb f "nnum_push") &&
      AguaLPendingPinEffects.persistent es = true) in Allowed.
    apply andb_true_iff in Allowed as [Name _].
    apply orb_true_iff in Name as [A|A]; apply String.eqb_eq in A; subst f.
    + exact (resources CAnon _ _ (AguaLPendingPinPushes.frame CAnon _ _ _ _ _ Call) Live I).
    + exact (resources CNum _ _ (AguaLPendingPinPushes.frame CNum _ _ _ _ _ Call) Live I).
  - exact (C.pushes "canon_eq_list" k args (heap s) x owner n outputs f es u vs ws v
      Allowed Path Args Call Before).
Qed.

Theorem named x k i m t :
  Resources m -> Named k i m t -> Observed x m -> Closed x -> Current x t.
Proof.
  intros Live Trace Before Off.
  destruct Trace as (offset & len & entered & results & start & Load & Size & Entry &
      Call & Positive & Field & At & Work).
  destruct Work as (blocks & packed & table & ready & rom & pinned & args & answers & last &
    Copy & Convert & Decode & Compare & Final & _). subst t.
  assert (First : Current x (heap start)).
  { rewrite At. exact (begin_state _ _ Before Off Live). }
  pose proof (frame x "ind_block_to_erec" _ _ _ _ _ eq_refl Copy First) as Packed.
  pose proof (frame x "er_to_iw" _ _ _ _ _ eq_refl Convert Packed) as Ready.
  pose proof (named_rom x _ _ _ _ Decode Ready) as Pinned.
  exact (compare _ _ _ _ _ _ Compare Pinned).
Qed.

Theorem writes x fuel i m : Resources m -> B.Writes x fuel i m.
Proof.
  intros Live k t Depth Tag Kind Trace Before Off.
  exact (proj2 (named x k i m t Live Trace Before Off)).
Qed.

Theorem guard x fuel i s values t :
  Resources (heap s) -> Observed x (heap s) -> Closed x ->
  invoke P (exec P fuel) "and_pin_ok" [i] s = Ok (values,t) ->
  Current x (heap t).
Proof.
  intros Live Before Off Run.
  destruct (B.named_case _ _ _ _ _ Run) as [Same|(k & Fuel & Tag & Kind & Case)].
  - rewrite Same. exact (begin_state _ _ Before Off Live).
  - exact (named _ _ _ _ _ Live Case Before Off).
Qed.

End AguaLPendingRomInstall.
Print Assumptions AguaLPendingRomInstall.targets AguaLPendingRomInstall.decoder
  AguaLPendingRomInstall.named_rom AguaLPendingRomInstall.compare AguaLPendingRomInstall.named
  AguaLPendingRomInstall.writes AguaLPendingRomInstall.guard.
