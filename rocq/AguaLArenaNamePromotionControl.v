(** F7 source candidate: literal control trees and finite call observations.
    No typed recursive correctness, allocation success or physical frame is
    an input. Interpreter fuel and the source word argument stay distinct. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaSlots
 AguaLArenaLevelColumnCode AguaLArenaNamePromotionReaderExpr
 AguaCheckerSourcePart040 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaSlots
 AguaLArenaLevelColumnCode AguaLArenaNamePromotionReaderExpr.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionControl.

Definition pnAbortGuard c := Ite c(Stop(Const(W 0)))Skip.
Definition pnCountGuard base := Compare Ule(Ld64 1(Binary BAdd(Const base)(Var 3)))(Var 4).
Definition pnAnonBody := Seq(pnAbortGuard(pnCountGuard(W 34)))
 (Seq(Call[8%nat]"pi_nanon"[])(Return[Var 8])).
Definition pnStringBody := Seq(pnAbortGuard(pnCountGuard(W 36)))
 (Seq(Assign 5 pnArmStringParent)
 (Seq(Assign 6 pnArmStringOffset)
 (Seq(Assign 7 pnArmStringLength)
 (Seq(Call[5%nat]"promote_n"[Var 0;Var 5])
 (Seq(Call[8%nat]"pi_nstr"[Var 5;Var 6;Var 7])(Return[Var 8])))))).
Definition pnNumberBody := Seq(pnAbortGuard(pnCountGuard(W 38)))
 (Seq(Assign 5 pnArmNumberParent)
 (Seq(Assign 6 pnArmNumberValue)
 (Seq(Call[5%nat]"promote_n"[Var 0;Var 5])
 (Seq(Call[8%nat]"pi_nnum"[Var 5;Var 6])(Return[Var 8]))))).
Definition pnArmBody := Seq(Assign 2 pnArmTagRead)
 (Seq(Assign 3 pnArmTierRead)
 (Seq(Assign 4 pnArmIndexRead)
 (Seq(pnAbortGuard pnArmWidthGuard)
 (Seq(pnAbortGuard pnArmClosedGuard)
 (Seq(Ite(Compare Eq(Var 2)(Const(W 0)))pnAnonBody Skip)
 (Seq(Ite(Compare Eq(Var 2)(Const(W 1)))pnStringBody Skip)
 (Seq(Ite(Compare Eq(Var 2)(Const(W 2)))pnNumberBody Skip)(Stop(Const(W 0)))))))))).
Definition exactPnArm := FunDecl 2 9 pnArmBody.

Definition pnMemoValueExpr := Ld64 146
 (Binary BAdd(Binary BMul(Var 3)(Const(W 4)))(Const(W 3))).
Definition pnOuterTail := Seq(Call[5%nat]"pn_arm"[Binary BSub(Var 0)(Const(W 1));Var 1])
 (Seq(Call[2%nat;3%nat;4%nat]"pn_find"[Var 1;Const(W 0)])
 (Seq(Call[6%nat]"pn_put"[Var 1;Const(W 0);Var 5;Var 2;Var 3])(Return[Var 5]))).
Definition pnOuterBody := Seq(pnAbortGuard(Compare Eq(Var 0)(Const(W 0))))
 (Seq(Ite(Compare Eq(handleTierExpr(Var 1))(Const(W 0)))(Return[Var 1])Skip)
 (Seq(Call[2%nat;3%nat;4%nat]"pn_find"[Var 1;Const(W 0)])
 (Seq(Ite(Compare Ne(Var 2)(Const(W 0)))(Return[pnMemoValueExpr])Skip)pnOuterTail))).
Definition exactPromoteN := FunDecl 2 7 pnOuterBody.

Theorem pn_arm_full_literal : exactPnArm=AguaCheckerSourceFn1307.
Proof. reflexivity. Qed.
Theorem promote_n_full_literal : exactPromoteN=AguaCheckerSourceFn1347.
Proof. reflexivity. Qed.

(** A concrete event includes actual returned words and exact assignment.
    It does not assume return arity, child semantics or read-only heaps. *)
Definition PNCall p fuel name args destinations before returned middle after : Prop :=
 invoke p(exec p fuel)name args before=Ok(returned,middle) /\
 locals middle=locals before /\ after=setLocs middle destinations returned.

Lemma pn_call_observation p fuel name args destinations before returned middle :
 invoke p(exec p fuel)name args before=Ok(returned,middle) ->
 PNCall p fuel name args destinations before returned middle(setLocs middle destinations returned).
Proof. intro Run;split;[exact Run|split;[eapply invoke_locals;exact Run|reflexivity]]. Qed.

Lemma pn_set_locs_unchanged s destinations returned x :
 ~In x destinations -> locals(setLocs s destinations returned)x=locals s x.
Proof.
 revert s returned;induction destinations as[|head rest IH];intros s returned Absent;[reflexivity|].
 cbn[setLocs];rewrite IH by(intro Inside;apply Absent;right;exact Inside).
 cbn[setLoc locals];destruct(Nat.eqb x head)eqn:Same;[|reflexivity].
 apply Nat.eqb_eq in Same;subst x;exfalso;apply Absent;left;reflexivity.
Qed.

Theorem pn_call_saved_local p fuel name args destinations before returned middle after x :
 PNCall p fuel name args destinations before returned middle after -> ~In x destinations ->
 locals after x=locals before x.
Proof.
 intros[Run[Locals After]]Absent;rewrite After,pn_set_locs_unchanged by exact Absent.
 rewrite Locals;reflexivity.
Qed.

Theorem pn_call_assigned_one p fuel name args destination before returned middle after :
 PNCall p fuel name args[destination]before returned middle after ->
 locals after destination=hd(W 0)returned.
Proof.
 intros[Run[Locals After]];rewrite After;cbn[setLocs setLoc locals];rewrite Nat.eqb_refl;reflexivity.
Qed.

Theorem pn_call_assigned_probe p fuel before returned middle after :
 PNCall p fuel "pn_find"[locals before 1;W 0][2%nat;3%nat;4%nat]before returned middle after ->
 locals after 2=hd(W 0)returned /\
 locals after 3=hd(W 0)(tl returned) /\
 locals after 4=hd(W 0)(tl(tl returned)).
Proof. intros[Run[Locals After]];rewrite After;repeat split;reflexivity. Qed.

Theorem pn_source_predecessor f : eqb f(W 0)=false ->
 f<>W 0 /\ U(sub f(W 1))=U f-1 /\
 Z.to_nat(U f)=Datatypes.S(Z.to_nat(U(sub f(W 1)))).
Proof.
 intro Guard;split;[apply(proj1(eqb_false _ _));exact Guard|].
 unfold eqb in Guard;rewrite zero_unsigned in Guard;apply Z.eqb_neq in Guard.
 pose proof(U_range f)as Range.
 assert(Value:U(sub f(W 1))=U f-1).
 { rewrite sub_unsigned,one_unsigned,Z.mod_small;lia. }
 split;[exact Value|rewrite Value;rewrite <-Z2Nat.inj_succ by lia;f_equal;lia].
Qed.

End AguaLArenaNamePromotionControl.
Print Assumptions AguaLArenaNamePromotionControl.pn_arm_full_literal.
Print Assumptions AguaLArenaNamePromotionControl.promote_n_full_literal.
Print Assumptions AguaLArenaNamePromotionControl.pn_call_observation.
Print Assumptions AguaLArenaNamePromotionControl.pn_set_locs_unchanged.
Print Assumptions AguaLArenaNamePromotionControl.pn_call_saved_local.
Print Assumptions AguaLArenaNamePromotionControl.pn_call_assigned_one.
Print Assumptions AguaLArenaNamePromotionControl.pn_call_assigned_probe.
Print Assumptions AguaLArenaNamePromotionControl.pn_source_predecessor.
