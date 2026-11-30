(** Full declaration payloads survive source-graph extension when their actual
    name and expression readbacks survive. The level graph may also grow. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontDeclRowMeaning
 AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontInductiveCvMeaning AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentRule.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontDeclRowMeaning
 AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontInductiveCvMeaning AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentRule.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveReadbackFrame.
Record InductiveReadbackFrame levels nextLevels m final:Prop:={
 inductive_name_readback:forall h n,FrontNameMeaning m h n->FrontNameMeaning final h n;
 inductive_expr_readback:forall h e,FullExpressionReadback levels m h e->FullExpressionReadback nextLevels final h e
}.
Local Opaque U W add.
Theorem permanent_cv_readback_frame levels nextLevels m final q decoded:
 InductiveReadbackFrame levels nextLevels m final->PermanentCvMeaning levels m q decoded->
 (forall index,(index<4)%nat->readWord final(tier0 68)(add q(W(Z.of_nat index)))=readWord m(tier0 68)(add q(W(Z.of_nat index))))->
 (forall base count,ParamSlice m base count->readWord m(tier0 68)(add q(W 1))=add base(W 1)->paramWords final base count=paramWords m base count)->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 PermanentCvMeaning nextLevels final q decoded.
Proof.
 intros[Names Exprs][nh[th[base[count[cv[Fields[Slice[Name[Params[Ty Decode]]]]]]]]]]Cells Words Growth.
 exists nh,th,base,count,cv;split.
 - destruct Fields as[NameRead[PointerRead[CountRead TypeRead]]];unfold PermanentCvFields.
   pose proof(Cells 0%nat ltac:(lia))as Zero;rewrite add_zero in Zero.
   assert(One:readWord final(tier0 68)(add q(W 1))=readWord m(tier0 68)(add q(W 1)))by exact(Cells 1%nat ltac:(lia)).
   assert(Two:readWord final(tier0 68)(add q(W 2))=readWord m(tier0 68)(add q(W 2)))by exact(Cells 2%nat ltac:(lia)).
   assert(Three:readWord final(tier0 68)(add q(W 3))=readWord m(tier0 68)(add q(W 3)))by exact(Cells 3%nat ltac:(lia)).
   rewrite Zero,One,Two,Three;repeat split;assumption.
 - split;[eapply param_slice_monotone;[exact Slice|exact Growth]|split;[apply Names;exact Name|split]].
   + rewrite Words;[|exact Slice|exact(proj1(proj2 Fields))].
     induction Params;constructor;[apply Names;exact H|exact IHParams].
   + split;[apply Exprs;exact Ty|exact Decode].
Qed.
Theorem permanent_rule_readback_frame levels nextLevels m final q decoded:
 InductiveReadbackFrame levels nextLevels m final->PermanentRuleMeaning levels m q decoded->
 (forall index,(index<11)%nat->readWord final(tier0 68)(permanentAddress q index)=readWord m(tier0 68)(permanentAddress q index))->
 PermanentRuleMeaning nextLevels final q decoded.
Proof.
 intros[Names Exprs](nh&fields&eh&name&rhs&Fields&Name&Rhs&Decode)Cells.
 exists nh,fields,eh,name,rhs;split;[intros index Bound;rewrite Cells by exact Bound;apply Fields;exact Bound|split].
 - apply Names;exact Name.
 - split;[apply Exprs;exact Rhs|exact Decode].
Qed.
End AguaLFrontInductiveReadbackFrame.
Print Assumptions AguaLFrontInductiveReadbackFrame.permanent_rule_readback_frame.
