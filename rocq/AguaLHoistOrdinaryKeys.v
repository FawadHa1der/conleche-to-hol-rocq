(** Ordinary declaration rows expose exactly the type/value expression
    handles selected by hoist_deps_of; quotient rows contribute no keys. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
 AguaLFrontApplyDeclCode AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime SourceUsedConstantsDeclarations.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
 AguaLFrontApplyDeclCode AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime SourceUsedConstantsDeclarations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistOrdinaryKeys.
Definition selected(tag type value:word):=if X64Words.eqb tag(W 1)then[type]
 else if X64Words.eqb tag(W 2)||X64Words.eqb tag(W 3)||X64Words.eqb tag(W 4)then[type;value]else[].
Definition ordinaryKeys m base:=selected(readWord m(tier0 67)base)
 (readWord m(tier0 67)(add base(W 4)))(readWord m(tier0 67)(add base(W 5))).
Theorem form levels m cv value height tag auxiliary declaration typeHandle valueHandle:
 DeclarationForm cv value height[tag;auxiliary]declaration->
 FullExpressionReadback levels m typeHandle(cv_type cv)->
 (declHasValue tag=true->FullExpressionReadback levels m valueHandle value)->
 Forall2(FullExpressionReadback levels m)(selected tag typeHandle valueHandle)(declarationExpressions declaration).
Proof.
 intros Form TypeRead Value;inversion Form;subst;cbn[selected declarationExpressions].
 all:try apply Forall2_nil.
 all:apply Forall2_cons;[exact TypeRead|].
 all:try apply Forall2_nil.
 all:apply Forall2_cons;[apply Value;reflexivity|apply Forall2_nil].
Qed.
Theorem row levels m index declaration:LiveDeclarationRow levels m index declaration->
 Forall2(FullExpressionReadback levels m)(ordinaryKeys m(declRowBase index))(declarationExpressions declaration).
Proof.
 intros[(cv & value & [Name[Params TypeRead]] & Form & Body)Slice].
 pose proof(form levels m cv value(nth 7(declarationRow m index)(W 0))(nth 0(declarationRow m index)(W 0))
 (nth 6(declarationRow m index)(W 0))declaration(nth 4(declarationRow m index)(W 0))(nth 5(declarationRow m index)(W 0))Form TypeRead Body)as Keys.
 cbn[declarationRow seq map nth]in Keys;unfold declField in Keys;rewrite add_zero in Keys;exact Keys.
Qed.
End AguaLHoistOrdinaryKeys.
Print Assumptions AguaLHoistOrdinaryKeys.row.
