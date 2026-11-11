(** Different recorded entries of a matching constructor need not have
    identical recursive parameters. Their actual K53 checks nevertheless
    give the same generated argument domains and indices up to annotation
    erasure, sufficient to reuse the real rule's induction hypotheses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockRecursor BlockRecCheck OpenSyntaxFacts
  CtorCheckFacts ClassFieldFacts CallSubstitutionSyntax CallIndexOpening CallDomainOpening.
Import ListNotations.
Unset Implicit Arguments.
Module CallEntryTransfer.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Theorem checked:forall ops env p tys mc tele major field field',
  targetK53 ops env p tys mc tele major field=ret true->
  targetK53 ops env p tys mc tele major field'=ret true->forall g c D vs indices,
  nth c(genClasses g)defaultMajor=mc->ihParts g c(length tele)field D=Some(vs,indices)->
  exists vs' indices',ihParts g c(length tele)field' D=Some(vs',indices') /\
    length vs=length vs' /\
    map eraseFVarTys(map fvarTypeD vs)=map eraseFVarTys(map fvarTypeD vs') /\
    map eraseFVarTys indices=map eraseFVarTys indices'.
Proof.
  intros ops env p tys mc tele major field field' accepted accepted' g c D vs indices cls parts.
  destruct(ClassFieldFacts.targetK53_parts _ _ _ _ _ _ _ _ accepted)
    as[ds[raw[n[us[lvls[strip[head[majorhead[domains[arity[indexes rest]]]]]]]]]]].
  destruct(ClassFieldFacts.targetK53_parts _ _ _ _ _ _ _ _ accepted')
    as[ds'[raw'[n'[us'[lvls'[strip'[head'[majorhead'[domains'[arity'[indexes' rest']]]]]]]]]]].
  destruct(CallDomainOpening.exists_opening _ _(CallDomainOpening.strip_shape _ _ _ _ strip')D)as[vs'[leaf' opened']].
  unfold ihParts in parts;destruct(openPisAtFvars(length tele)field D)as[[actual leaf]|]eqn:opened;try discriminate.
  inversion parts;subst actual indices;clear parts.
  exists vs',(skipn(majorNumParams mc)(getAppArgs leaf'));split.
  - unfold ihParts;rewrite opened',cls;reflexivity.
  - split.
    + destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)as[count _].
      destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened')as[count' _];congruence.
    + split.
      * apply ConstructorCheckFacts.exprListEq_sound in domains,domains'.
        eapply(CallDomainOpening.opened _ field field');[|exact opened|exact opened'].
        eapply CallDomainOpening.strips;[exact strip|exact strip'|congruence].
      * rewrite cls;apply ConstructorCheckFacts.exprListEq_sound in indexes,indexes'.
        assert(tied:CallIndexOpening.Indices(majorNumParams mc)raw raw').
        { split;[exists n,us;exact head|split;[exists n',us';exact head'|congruence]]. }
        exact(proj2(proj2(CallIndexOpening.opened _ _ field field' _ _ _ _ _
          (CallIndexOpening.strips _ _ _ _ _ _ _ _ strip strip' tied)opened opened'))).
Qed.
Theorem domains_at:forall xs ys,map eraseFVarTys(map fvarTypeD xs)=map eraseFVarTys(map fvarTypeD ys)->
  forall j a b,nth_error(map fvarTypeD xs)j=Some a->nth_error(map fvarTypeD ys)j=Some b->ErasedEq a b.
Proof.
  intros xs ys equal j a b left right;pose proof(f_equal(fun zs=>nth_error zs j)equal)as same;cbn beta in same.
  rewrite !nth_error_map with(f:=eraseFVarTys)in same;rewrite left,right in same;injection same;trivial.
Qed.
End CallEntryTransfer.
Print Assumptions CallEntryTransfer.checked.
