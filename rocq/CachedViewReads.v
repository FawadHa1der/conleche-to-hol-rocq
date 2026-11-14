(** Cached stored reads and head tests are exactly congruent in the lookup.
    This holds for arbitrary memo contents, including failures and misses. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedMap CachedMemo CachedState CachedStored
 CachedGuards CachedCoreCalls CachedPointwise.
Unset Implicit Arguments.
Module CachedViewReads.
Import BlockInstallation CachedState CachedPointwise.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem types n us:Same(CachedStored.constTyAtM a n us)(CachedStored.constTyAtM b n us).
Proof.
 intro s;unfold CachedStored.constTyAtM,CachedMemo.run.
 rewrite(CachedStored.type_ext _ _ Read);reflexivity.
Qed.
Theorem values n us:Same(CachedStored.constValAtM a n us)(CachedStored.constValAtM b n us).
Proof.
 intro s;unfold CachedStored.constValAtM,CachedMemo.run.
 rewrite(CachedStored.value_ext _ _ Read);reflexivity.
Qed.
Theorem rules c j us:Same(CachedStored.ruleRhsAtM a c j us)(CachedStored.ruleRhsAtM b c j us).
Proof.
 intro s;unfold CachedStored.ruleRhsAtM,CachedMemo.run.
 rewrite(CachedStored.rhs_ext _ _ Read);reflexivity.
Qed.
Theorem heads e:CachedGuards.isCtorAppC a e=CachedGuards.isCtorAppC b e/\
 CachedGuards.headHintC a e=CachedGuards.headHintC b e/\
 CachedGuards.unfoldableHeadC a e=CachedGuards.unfoldableHeadC b e/\
 CachedGuards.etaCtorShapeC a e=CachedGuards.etaCtorShapeC b e.
Proof.
 unfold CachedGuards.isCtorAppC,CachedGuards.headHintC,CachedGuards.unfoldableHeadC,CachedGuards.etaCtorShapeC.
 destruct(getAppFn e);try(repeat split;reflexivity);rewrite Read;repeat split;reflexivity.
Qed.
Theorem unfold_definition e:Same(CachedCoreCalls.unfoldDefinitionI a e)(CachedCoreCalls.unfoldDefinitionI b e).
Proof.
 unfold CachedCoreCalls.unfoldDefinitionI;destruct(getAppFn e);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 destruct(Nat.eqb(length l)(length(cv_lparams val)));[|apply reflexive].
 apply bind_same;[apply values|intro;apply reflexive].
Qed.
End Reads.
End CachedViewReads.
Print Assumptions CachedViewReads.types.
Print Assumptions CachedViewReads.unfold_definition.
