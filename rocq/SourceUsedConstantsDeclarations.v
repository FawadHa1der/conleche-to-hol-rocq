(** Source dependency membership for every declaration, including all
    inductive block member types and every recursor rule right-hand side. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceUsedConstants SourceUsedConstantsReferences SourceUsedConstantsSequence.
Import ListNotations SourceUsedConstants SourceUsedConstantsReferences SourceUsedConstantsSequence.
Unset Implicit Arguments.
Module SourceUsedConstantsDeclarations.
Definition infoExpressions ci:=cv_type(toConstantVal ci)::match ci with CIRec _ _ _ rules=>map rr_rhs rules|_=>[]end.
Definition declarationExpressions declaration:=match declaration with
 |DeclAxiom cv=>[cv_type cv]
 |DeclDefn cv value _|DeclThm cv value|DeclOpaque cv value=>[cv_type cv;value]
 |DeclInd block _=>concat(map infoExpressions block)
 |DeclBasis _|DeclQuot _ _=>[]end.
Theorem rules st entries:
 fold_left(fun current rule=>visit current(rr_rhs rule))entries st=visitMany st(map rr_rhs entries).
Proof.
 revert st;induction entries as[|rule rest IH];intro st;[reflexivity|cbn[fold_left map visitMany];apply IH].
Qed.
Theorem info_sequence st ci:info st ci=visitMany st(infoExpressions ci).
Proof. destruct ci;cbn[info infoExpressions toConstantVal visitMany fold_left map];try reflexivity;apply rules. Qed.
Theorem block_sequence st block:fold_left info block st=visitMany st(concat(map infoExpressions block)).
Proof.
 revert st;induction block as[|entry rest IH];intro st;[reflexivity|].
 cbn[fold_left concat map];rewrite IH,SourceUsedConstantsSequence.append,info_sequence;reflexivity.
Qed.
Theorem used_sequence declaration:used declaration=snd(visitMany([],[])(declarationExpressions declaration)).
Proof.
 destruct declaration;cbn[used declarationExpressions visitMany fold_left visit fst snd];try reflexivity.
 rewrite block_sequence;reflexivity.
Qed.
Theorem exact_membership declaration name:
 In name(used declaration)<->In name(referencesMany(declarationExpressions declaration)).
Proof. rewrite used_sequence;apply SourceUsedConstantsSequence.from_empty. Qed.
End SourceUsedConstantsDeclarations.
Print Assumptions SourceUsedConstantsDeclarations.exact_membership.
