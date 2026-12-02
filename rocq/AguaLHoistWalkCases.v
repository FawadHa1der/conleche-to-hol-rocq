(** Every successful actual dispatch selects the arm dictated by its
    physical constructor tag; leaves return and constants call note. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPackKey
 AguaLArenaExprGraph AguaLArenaExprViewProjection AguaLFrontIdGet AguaLExprViewCases
 AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode AguaLHoistWalkArms.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPackKey
 AguaLArenaExprGraph AguaLArenaExprViewProjection AguaLFrontIdGet AguaLExprViewCases
 AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode AguaLHoistWalkArms.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistWalkCases.
Definition constantField node s:=match node with NodeConst name _=>
 keyLow(readWord(heap s)(tierA 18(locals s 12))(locals s 13))=name|_=>True end.
Local Opaque U W add mul sub ld64 eqb half32b invoke walkConstArm walkAppArm walkNarrowArm walkLeaf.
Theorem selected p k node s signal final:
 locals s 11=W(nodeTag node)->step p k walkCases s=Ok(signal,final)->
 step p k(selectedBranch node)s=Ok(signal,final).
Proof.
 intros Tag Run;pose proof(AguaLHoistWalkArms.returns p k node s)as Returns.
 unfold walkCases,walkCase in Run;destruct node;cbn[nodeTag]in Tag;cbn[selectedBranch]in Returns|-*.
 all:cbn[step evalC evalCmp evalE bind]in Run;rewrite Tag in Run.
 all:repeat match type of Run with
 |context[eqb(W ?a)(W ?b)]=>let B:=eval vm_compute in(Z.eqb a b)in change(eqb(W a)(W b))with B in Run;
   cbn[step evalC evalCmp evalE bind]in Run;try rewrite Tag in Run
 end.
 all:match goal with |-step ?program ?continuation ?branch ?start=Ok(?result,?last)=>
 destruct(step program continuation branch start)as[[seen after]|error]eqn:Branch;cbn[bind]in Run;[|discriminate]end.
 all:first[destruct(Returns _ _ Branch)as[returned Returned]|destruct(Returns _ _ eq_refl)as[returned Returned]].
 all:subst seen;cbn[bind]in Run;injection Run as Signal Final;subst signal final;reflexivity.
Qed.
Theorem cases p k node s signal final:
 locals s 11=W(nodeTag node)->constantField node s->
 step p k walkCases s=Ok(signal,final)->branchResult p k node s signal final.
Proof.
 intros Tag Constant Run;apply(selected p k node s signal final Tag)in Run.
 destruct node;cbn[selectedBranch]in Run;cbn[branchResult];cbn[constantField]in Constant.
 all:try(exact(AguaLHoistWalkArms.narrow p k _ _ s signal final Run)).
 all:try(exact(AguaLHoistWalkArms.application p k s signal final Run)).
 all:try(destruct(AguaLHoistWalkArms.leaf p k _ s signal final Run)as[Signal Final];subst final;exact(conj Signal eq_refl)).
 pose proof(AguaLHoistWalkArms.constant p k s signal final Run)as Call;rewrite Constant in Call;exact Call.
Qed.
End AguaLHoistWalkCases.
Print Assumptions AguaLHoistWalkCases.cases.
