(** Full installed member records determine the actual type/RHS keys and
    raw expression readbacks, with exactly their decoded source references. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning
 AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning AguaLFrontInductiveInstallInfo
 SourceUsedConstantsReferences SourceUsedConstantsSequence SourceUsedConstantsDeclarations
 AguaLHoistBlockCode AguaLHoistMemberKeys AguaLHoistInfoReadback AguaLHoistRuleVectorReadback AguaLHoistRuleReferences.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning
 AguaLFrontInductiveTypeTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveRecMeaning AguaLFrontInductiveInstallInfo
 SourceUsedConstantsReferences SourceUsedConstantsSequence SourceUsedConstantsDeclarations AguaLHoistBlockCode AguaLHoistMemberKeys.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistInfoKeys.
Local Opaque U W add readWord.
Theorem source levels m lower pointer info:PermanentIndInfo levels m lower pointer info->
 exists keys expressions,MemberKeys m pointer keys/\Forall2(FullExpressionReadback levels m)keys expressions/\
 referencesMany expressions=referencesMany(infoExpressions info).
Proof.
 intro Meaning;destruct(AguaLHoistInfoReadback.info_type levels m lower pointer info Meaning)as[expression[TypeRead TypeRefs]].
 destruct Meaning as[Lower Meaning];destruct info as[cv|cv value hint|cv|cv caps|cv params fields|cv major minor rules];cbn[PermanentIndInfo toConstantVal]in Meaning,TypeRefs;try contradiction.
 - destruct Meaning as[Caps[Owned[[Tag[Cv Rest]]Above]]].
   exists[memberType m pointer],[expression];split.
   + exists[];split;[reflexivity|rewrite Tag;change(X64Words.eqb(W 3)(W 5))with false;reflexivity].
   + split;[constructor;[exact TypeRead|constructor]|cbn[referencesMany infoExpressions toConstantVal map concat];rewrite TypeRefs;reflexivity].
 - destruct Meaning as[Owned[[Tag[Cv Rest]]Above]].
   exists[memberType m pointer],[expression];split.
   + exists[];split;[reflexivity|rewrite Tag;change(X64Words.eqb(W 4)(W 5))with false;reflexivity].
   + split;[constructor;[exact TypeRead|constructor]|cbn[referencesMany infoExpressions toConstantVal map concat];rewrite TypeRefs;reflexivity].
 - destruct Meaning as[Owned[[Tag[Cv[Major[Minor[base[count[Base[Count[Size Vector]]]]]]]]]Above]].
   assert(Fits:Z.of_nat(List.length rules)<wordModulus)by(rewrite <-Size;exact(proj2(U_range count))).
   destruct(AguaLHoistRuleVectorReadback.vector levels m base rules Vector Fits)
    as[keys[expressions[Keys[Length[Reads References]]]]].
   exists(memberType m pointer::keys),(expression::expressions);split.
   + exists keys;split;[reflexivity|rewrite Tag,X64Words.eqb_refl,Base,Count;split;[rewrite Length;exact Size|exact Keys]].
   + split;[constructor;[exact TypeRead|exact Reads]|].
     cbn[referencesMany infoExpressions toConstantVal map concat];rewrite TypeRefs.
     change(references(cv_type cv)++referencesMany expressions=references(cv_type cv)++referencesMany(map rr_rhs rules)).
     rewrite(AguaLHoistRuleReferences.sequence expressions rules References);reflexivity.
Qed.
End AguaLHoistInfoKeys.
Print Assumptions AguaLHoistInfoKeys.source.
