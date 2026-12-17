(** Read a complete ROM name by induction on the actual
    remaining execution fuel. A single initial resource witness
    suffices, even across recursive string copies. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLReadOnlyCalls AguaLArenaPool AguaLPendingPinReach
  AguaLPendingParamNamesRomPool AguaCheckerSourcePart045.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLReadOnlyCalls AguaLArenaPool AguaLPendingParamNamesRomPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesRom.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Lemma readonly : ReadOnlyClosed (String.eqb "rom_u64") P.
Proof. apply read_only_program_closed. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U invoke exec poolTop.
Definition Read k := forall args s vs t, Ready (heap s) ->
  invoke P (exec P k) "rom_name" args s = Ok (vs,t) ->
  RomResult (heap t) (hd (W 0) vs).
Lemma suffix k cursor s r t :
  RomResult (heap s) (locals s 2) ->
  step P (exec P k)
    (Seq (Ite (Compare Ule (Const (W 4294967296)) (Var 2)) (Stop (Const (W 0))) Skip)
      (Return [Var 2;cursor])) s = Ok (r,t) ->
  RomResult (heap t) (hd (W 0) (retVal r)).
Proof.
  intros Known Run.
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Run) as [_ Done].
  cbn [step] in Done. destruct (bind_ok Done) as [values [Eval Last]].
  cbn [evalArgs evalE bind] in Eval. destruct (bind_ok Eval) as [more [_ Reply]].
  injection Reply as Out. subst values. injection Last as Signal State. subst r t. exact Known.
Qed.
Lemma child k args s u :
  Read k -> Ready (heap s) ->
  step P (exec P k) (Call [2%nat;3%nat] "rom_name" args) s = Ok (Normal,u) ->
  RomResult (heap u) (locals u 2).
Proof.
  intros IH Good Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (xs & vs & t & _ & Call & Last). subst u. exact (IH _ _ _ _ Good Call).
Qed.
Lemma numeral k es s u :
  RomResult (heap s) (locals s 2) ->
  step P (exec P k) (Call [4%nat] "rom_u64" es) s = Ok (Normal,u) ->
  RomResult (heap u) (locals u 2).
Proof.
  intros Known Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (xs & vs & t & _ & Call & Last). subst u.
  pose proof (read_only_call _ P k "rom_u64" _ _ _ _ readonly eq_refl Call) as Back.
  subst t. exact Known.
Qed.
Lemma written k start s u :
  RomResult (heap s) (locals s 2) ->
  step P (exec P k) (Call [5%nat] "rom_put" [start;Var 4]) s = Ok (Normal,u) ->
  RomResult (heap u) (locals u 2) /\ U (locals u 5) + U (locals u 4) <= U (poolTop (heap u)).
Proof.
  intros Known Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (xs & vs & t & Eval & Call & Last).
  cbn [evalArgs evalE bind] in Eval.
  destruct (evalE start s) as [base|err];cbn [bind] in Eval;[|discriminate].
  injection Eval as Eq. subst xs u.
  change (RomResult (heap t) (locals t 2) /\ U (hd (W 0) vs) + U (locals t 4) <= U (poolTop (heap t))).
  rewrite (@invoke_locals _ _ _ _ _ _ _ Call).
  exact (put _ _ _ _ _ _ _ Known Call).
Qed.
Lemma body_read k s r t : Read k -> Ready (heap s) ->
  step P (exec P k) (body AguaCheckerSourceFn1456) s = Ok (r,t) ->
  RomResult (heap t) (hd (W 0) (retVal r)).
Proof.
  intros IH Start Body. cbn [body AguaCheckerSourceFn1456] in Body.
  destruct (AguaLPendingPinReadLevel.tagged _ _ _ _ _ _ _ Body) as (a & Old & Test).
  rewrite <- Old in Start.
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Test eq_refl) as [[_ Zero]|[_ More]].
  { destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Zero) as (b & Load & Done).
    destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Load)
      as (args & vs & u & Args & Call & Last).
    cbn [evalArgs] in Args. injection Args as Eq. subst args b.
    refine (suffix _ _ _ _ _ _ Done). exact (anon _ _ _ _ Start Call). }
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ More) as (b & Rec & Tail).
  pose proof (child _ _ _ _ IH Start Rec) as Parent.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Tail) as (c & Num & Branch).
  pose proof (numeral _ _ _ _ Parent Num) as Here.
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Branch eq_refl) as [[_ Str]|[_ Numeric]].
  - destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Str) as (d & Store & Finish).
    destruct (written _ _ _ _ Here Store) as [Prev Bound].
    destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Finish) as (e & Load & Done).
    destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Load)
      as (args & vs & u & Args & Call & Last).
    cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args e.
    refine (suffix _ _ _ _ _ _ Done). exact (str _ _ _ _ _ _ _ Prev Bound Call).
  - destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Numeric) as [_ Finish].
    destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Finish) as (d & Load & Done).
    destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Load)
      as (args & vs & u & Args & Call & Last).
    cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args d.
    refine (suffix _ _ _ _ _ _ Done). exact (num _ _ _ _ _ _ Here Call).
Qed.
Theorem read k : Read k.
Proof.
  induction k as [|k IH];intros args s vs t Start Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingPinReach.rom_name_code Run)
      as (r & last & Body & Values & Final).
  - rewrite exec_zero in Body. discriminate.
  - rewrite exec_unroll in Body. subst vs t.
    exact (body_read k (State (heap s) (localsInit args)) r last IH Start Body).
Qed.
End AguaLPendingParamNamesRom.
