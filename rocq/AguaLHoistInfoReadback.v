(** Every installed block member exposes its physical type key and its
    decoded type references; only recursor rows expose a rule vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning AguaLFrontUtf8Declarations
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning
 AguaLFrontInductiveInstallInfo SourceUsedConstantsReferences SourceUsedConstantsUtf8.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning AguaLFrontUtf8Declarations
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning
 AguaLFrontInductiveInstallInfo SourceUsedConstantsReferences.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistInfoReadback.
Theorem type_key levels m q cv:PermanentCvMeaning levels m(add q(W 1))cv->
 exists expression,FullExpressionReadback levels m(readWord m(tier0 68)(add q(W 4)))expression/\
 references expression=references(cv_type cv).
Proof.
 intros[nh[th[base[count[raw[Fields[Slice[Name[Params[TypeRead Decode]]]]]]]]]].
 destruct Fields as[NameField[BaseField[CountField TypeField]]].
 rewrite add_assoc in TypeField;change(add(W 1)(W 3))with(W 4)in TypeField.
 exists(cv_type raw);rewrite TypeField;split;[exact TypeRead|].
 symmetry;exact(SourceUsedConstantsUtf8.expression _ _(proj2(proj2(decode_constant_metadata _ _ Decode)))).
Qed.
Local Opaque U W add readWord.
Theorem info_type levels m lower q info:PermanentIndInfo levels m lower q info->
 exists expression,FullExpressionReadback levels m(readWord m(tier0 68)(add q(W 4)))expression/\
 references expression=references(cv_type(toConstantVal info)).
Proof.
 intros[Lower Meaning];destruct info;cbn[PermanentIndInfo toConstantVal]in Meaning|-*;try contradiction.
 - destruct Meaning as[Caps[Owned[[Tag[Cv Rest]]Above]]];apply type_key;exact Cv.
 - destruct Meaning as[Owned[[Tag[Cv Rest]]Above]];apply type_key;exact Cv.
 - destruct Meaning as[Owned[[Tag[Cv Rest]]Above]];apply type_key;exact Cv.
Qed.
Theorem tag levels m lower q info:PermanentIndInfo levels m lower q info->
 X64Words.eqb(readWord m(tier0 68)q)(W 5)=match info with CIRec _ _ _ _=>true|_=>false end.
Proof.
 intros[Lower Meaning];destruct info;cbn[PermanentIndInfo toConstantVal]in Meaning|-*;try contradiction.
 - destruct Meaning as[Caps[Owned[[Tag Rest]Above]]];rewrite Tag;reflexivity.
 - destruct Meaning as[Owned[[Tag Rest]Above]];rewrite Tag;reflexivity.
 - destruct Meaning as[Owned[[Tag Rest]Above]];rewrite Tag;apply X64Words.eqb_refl.
Qed.
End AguaLHoistInfoReadback.
Print Assumptions AguaLHoistInfoReadback.info_type.
Print Assumptions AguaLHoistInfoReadback.tag.
