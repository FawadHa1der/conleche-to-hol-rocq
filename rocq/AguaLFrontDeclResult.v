(** Every actual declaration return has exactly the one endpoint word used
    by enclosing declaration-list scanners, including every rejection. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontByteGuard AguaLFrontDeclRead AguaLFrontDeclFields AguaLFrontDeclIteration AguaLFrontDeclLoop AguaLFrontDeclInvocation.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontByteGuard AguaLFrontDeclRead AguaLFrontDeclFields AguaLFrontDeclIteration AguaLFrontDeclLoop AguaLFrontDeclInvocation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclResult.
Definition oneWord values:=values=[hd(W 0)values].
Lemma decl_read_result r bit value s values last:
 declReadModel r bit value s=(Returned values,last)->oneWord values.
Proof.
 unfold declReadModel;repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 intro Return;inversion Return;reflexivity.
Qed.
Lemma decl_fields_result read fields s values last:
 declFieldsModel read fields s=(Returned values,last)->oneWord values.
Proof.
 induction fields as[|f rest IH];cbn[declFieldsModel];[intro Return;inversion Return;reflexivity|].
 destruct(eqb(locals s 5%nat)(W(declKey f)));[|exact IH].
 unfold declFieldModel;destruct(negb(eqb(evalBin BAnd(locals s 2%nat)
 (W(declBit f)))(W 0))).
 - intro Return;inversion Return;reflexivity.
 - apply decl_read_result.
Qed.
Lemma decl_iteration_result read fields required s values last:
 declIterationModel read fields required s=(Returned values,last)->oneWord values.
Proof.
 unfold declIterationModel;generalize(declMemberState s);intro ready;unfold declAfterModel.
 destruct(eqb(locals ready 3%nat)(W 0)),(eqb(locals ready 3%nat)(W 1));try(intro Return;inversion Return;reflexivity).
 unfold declContinueModel;destruct(declFieldsModel read fields ready)as[q next]eqn:Fields;destruct q;
 intro Return;try discriminate;inversion Return;subst;eapply decl_fields_result;exact Fields.
Qed.
Lemma decl_loop_result count read fields required s values last:
 declLoopFuel count read fields required s=Some(values,last)->oneWord values.
Proof.
 revert s;induction count as[|count IH];intros s Run;[discriminate|].
 cbn[declLoopFuel]in Run;destruct(declIterationModel read fields required s)as[q next]eqn:Iteration;destruct q;try discriminate.
 - eapply IH;exact Run.
 - inversion Run;subst;eapply decl_iteration_result;exact Iteration.
Qed.
Theorem decl_value_single read fields required m index:oneWord(declValue read fields required m index).
Proof.
 unfold declValue;destruct(byteGuardValue m index(W 123));[|reflexivity].
 destruct(declLoopFuel(declCount m index)read fields required(declInitial m index))as[[values last]|]eqn:Run;
 [eapply decl_loop_result;exact Run|reflexivity].
Qed.
End AguaLFrontDeclResult.
Print Assumptions AguaLFrontDeclResult.decl_value_single.
