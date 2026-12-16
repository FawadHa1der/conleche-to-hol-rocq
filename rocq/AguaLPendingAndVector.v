(** The recursive name scan cannot miss a protected member of a
    permanent decoded vector.  No assumptions about available fuel,
    constructor counts or absence of machine address wrap are needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourcePins X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
  AguaLFrontIdGet AguaLFrontUtf8Declarations AguaLInstallNameMask
  AguaLFrontInductiveCvMeaning AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallMap
  AguaLPinVectorCompose AguaCheckerSourceProgram AguaCheckerSourcePart000
  AguaLPendingInstallFrame AguaLPendingAndNames.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontIdGet
  AguaLFrontUtf8Declarations AguaLFrontInductiveCvMeaning AguaLFrontInductiveInstallInfo
  AguaLFrontInductiveInstallMap AguaLPendingInstallFrame AguaLPendingAndNames.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAndVector.
Local Notation P := AguaCheckerSourceProgram.

Definition scanTail :=
  Seq (Ite (test 3) (Return [Const (W 1)]) Skip)
    (Seq (Call [4%nat] "and_block_named"
      [Binary BAdd (Var 0) (Const (W 1));Binary BSub (Var 1) (Const (W 1))])
      (Return [Var 4])).
Definition scan :=
  Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 0))) (Return [Const (W 0)]) Skip)
  (Seq (Assign 2 (Ld64 68 (Var 0)))
  (Seq (Assign 3 (Binary BAnd (Ld64 68 (Binary BAdd (Var 2) (Const (W 1))))
    (Const (W 4294967295)))) scanTail)).

Lemma code : lookup P "and_block_named" = Some (FunDecl 2 5 scan).
Proof. change (lookup P "and_block_named" = Some AguaCheckerSourceFn0019). reflexivity. Qed.

Lemma one : U (W 1) = 1. Proof. reflexivity. Qed.
Lemma zero : U (W 0) = 0. Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke W U add mul sub X64Words.eqb ld64 test.

Lemma name graph levels base lower q info :
  NameStores graph base -> PermanentIndInfo levels base lower q info ->
  FrontNameMeaning base
    (evalBin BAnd (readWord base (tier0 68) (add q (W 1))) (W 4294967295))
    (ci_name info).
Proof.
  intros Stores [_ Meaning].
  assert (Cv : PermanentCvMeaning levels base (add q (W 1)) (toConstantVal info)).
  { destruct info as [cv|cv body hint|cv|cv caps|cv np nf|cv maj min rules]; try contradiction.
    - exact (proj1 (proj2 (proj1 (proj2 (proj2 Meaning))))).
    - exact (proj1 (proj2 (proj1 (proj2 Meaning)))).
    - exact (proj1 (proj2 (proj1 (proj2 Meaning)))). }
  destruct Cv as (nh & th & off & count & cv & [Read _] & _ & Name & _ & _ & Decode).
  unfold ci_name. rewrite Read, (proj1 (decode_constant_metadata _ _ Decode)).
  rewrite (AguaLInstallNameMask.identity graph base nh _ Stores Name). exact Name.
Qed.

Lemma shifted levels base lower off head tail :
  PermanentInfoVector levels base lower off (head::tail) ->
  PermanentInfoVector levels base lower (add off (W 1)) tail.
Proof.
  intros Vec j item At. rewrite add_assoc.
  change (add (W 1) (W (Z.of_nat j))) with (add (W (Z.of_nat 1)) (W (Z.of_nat j))).
  rewrite AguaLPinVectorCompose.natural_add. exact (Vec (Datatypes.S j) item At).
Qed.

Lemma previous n count :
  U count = Z.of_nat (Datatypes.S n) ->
  X64Words.eqb count (W 0) = false /\ U (sub count (W 1)) = Z.of_nat n.
Proof.
  intro Size. rewrite Nat2Z.inj_succ in Size. split.
  - apply X64Words.eqb_false. intro Eq. rewrite Eq, zero in Size. lia.
  - rewrite sub_unsigned, one. pose proof (U_range count).
    rewrite Z.mod_small by lia. lia.
Qed.

Lemma cell base m i v : Live base m -> ld64 m (tier0 68) i = Ok v ->
  v = readWord base (tier0 68) i.
Proof.
  intros [_ [_ Same]] Read. pose proof (front_id_ld64 _ _ _ _ Read) as Value.
  unfold readWord in *. rewrite Same in Value. symmetry. exact Value.
Qed.

Lemma recur k s sig t :
  step P (exec P k) scanTail s = Ok (sig,t) ->
  hd (W 0) (retVal sig) = W 0 ->
  evalC (test 3) s = Ok false /\
  exists values last, invoke P (exec P k) "and_block_named"
    [add (locals s 0) (W 1);sub (locals s 1) (W 1)] s = Ok (values,last) /\
    hd (W 0) values = W 0.
Proof.
  intros Run Miss. cbn [scanTail step] in Run.
  destruct (evalC (test 3) s) as [[|]|err];
    cbn [step evalArgs evalE evalBin bind] in Run; [| |discriminate].
  - injection Run as Signal Final. subst sig.
    change (W 1 = W 0) in Miss. apply (f_equal U) in Miss.
    rewrite one, zero in Miss. discriminate.
  - destruct (invoke P (exec P k) "and_block_named"
      [add (locals s 0) (W 1);sub (locals s 1) (W 1)] s)
      as [[values last]|err] eqn:Call; cbn [bind step evalArgs evalE] in Run; [|discriminate].
    injection Run as Signal Final. subst sig. split; [reflexivity|].
    exists values,last. split; [reflexivity|exact Miss].
Qed.

Definition named infos :=
  existsb (fun info => Name_mem (ci_name info) SourcePins.andPinNames) infos.

Local Opaque scanTail.
Theorem unseen graph levels base lower infos :
  NameStores graph base -> nameScratchOpen graph = false -> Pins base ->
  forall off count fuel s values t, Live base (heap s) ->
  PermanentInfoVector levels base lower off infos -> U count = Z.of_nat (List.length infos) ->
  invoke P (exec P fuel) "and_block_named" [off;count] s = Ok (values,t) ->
  hd (W 0) values = W 0 -> named infos = false.
Proof.
  intros Stores Closed PinsAt.
  induction infos as [|head tail IH]; intros off count fuel s values t Kept Vec Size Call Miss;
    [reflexivity|].
  destruct (previous (List.length tail) count Size) as [More Pred].
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Call) as (sig & last & Run & Values & _).
  rewrite Values in Miss.
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  cbn [body scan step evalC evalE evalCmp bind locals localsInit nth] in Run.
  rewrite More in Run. cbn [step evalE bind heap locals localsInit nth] in Run.
  destruct (ld64 (heap s) (tier0 68) off) as [q|err] eqn:Pointer;
    cbn [bind step evalE evalBin heap locals setLoc Nat.eqb] in Run; [|discriminate].
  destruct (ld64 (heap s) (tier0 68) (add q (W 1))) as [raw|err] eqn:Read;
    cbn [bind] in Run; [|discriminate].
  set (site := setLoc (setLoc (State (heap s) (localsInit [off;count])) 2 q)
    3 (evalBin BAnd raw (W 4294967295))).
  destruct (recur k site sig last Run Miss) as [First (vs & u & Next & Empty)].
  assert (Key : FrontNameMeaning base (locals site 3) (ci_name head)).
  { change (FrontNameMeaning base (evalBin BAnd raw (W 4294967295)) (ci_name head)).
    rewrite (cell _ _ _ _ Kept Read).
    destruct (Vec 0%nat head eq_refl) as (p & Slot & Info).
    change (readWord base (tier0 68) (add off (W 0)) = p) in Slot.
    rewrite add_zero in Slot.
    rewrite (cell _ _ _ _ Kept Pointer), Slot.
    exact (name graph levels base lower p head Stores Info). }
  pose proof (tested graph base site 3 _ Stores Closed (proj2 (proj1 Kept))
    Key PinsAt false First) as No.
  change (Name_mem (ci_name head) SourcePins.andPinNames || named tail = false).
  rewrite <- No.
  exact (IH (add off (W 1)) (sub count (W 1)) k site vs u Kept
    (shifted _ _ _ _ _ _ Vec) Pred Next Empty).
Qed.
End AguaLPendingAndVector.
