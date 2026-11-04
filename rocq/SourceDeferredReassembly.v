(** Reassemble the exact separable source declaration from its install
    guards and deferred group. Native definitions and reduce* opaques
    are excluded by their actual phase-A dispatch tests. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative NatOperationChecks NatOperationInstall NatDefinitionStage
  SourceValues SourceTrustStage SourceCheckerSplit SourceCheckDecl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeferredReassembly.
Import BlockInstallation SourceCheckerSplit.
Definition ordinary g:=match kind g with
  |DefinitionValue=>Name_mem(cv_name(header g))CoreNative.natOpNames ||Name_mem(cv_name(header g))CoreNative.natDivModNames=false
  |TheoremValue=>True
  |OpaqueValue=>Name_mem(cv_name(header g))SourceTrustStage.reduceOpNames=false end.
Definition declaration g hint:=match kind g with
  |DefinitionValue=>DeclDefn(header g)(value g)hint
  |TheoremValue=>DeclThm(header g)(value g)
  |OpaqueValue=>DeclOpaque(header g)(value g)end.
Definition info g hint:=match kind g with
  |DefinitionValue=>CIDefn(header g)(value g)hint|TheoremValue=>CIThm(header g)|OpaqueValue=>CIAxiom(header g)end.
Theorem run:forall mode ops pins env g hint,
  ordinary g->installHeader env(header g)=ret tt->
  (kind g<>TheoremValue->installValueGuards env(header g)(value g)=ret tt)->
  checkValueGroup ops env g=ret tt->SourceCheckDecl.check mode ops pins env(declaration g hint)=
    ret(mkEnv(info g hint::env_consts env)(env_tables env)).
Proof.
  intros mode ops pins env g hint ho hh hv hg.
  destruct(reassemble ops env g hh hv hg)as[hc hvalue].
  destruct g as[k cv val];destruct k;cbn[ordinary header kind value declaration info]in *.
  - apply orb_false_iff in ho as[hn hw];cbn[SourceCheckDecl.check].
    unfold NatDefinitionStage.check,NatOperationInstall.definitionStage;rewrite hc;cbn[bind ret].
    unfold SourceValues.checkDefnVal;rewrite hvalue;cbn[bind ret];unfold NatOperationChecks.checkStructural;rewrite hn;cbn[bind ret].
    change(Name_mem(cv_name cv)CoreNative.natOpWfNames=false)in hw;rewrite hw;reflexivity.
  - cbn[SourceCheckDecl.check];rewrite hc;cbn[bind ret];rewrite theorem_split,hg;reflexivity.
  - cbn[SourceCheckDecl.check];unfold SourceTrustStage.opaque;rewrite hc;cbn[bind ret].
    unfold SourceValues.checkOpaqueVal;rewrite hvalue;cbn[bind ret];rewrite ho;reflexivity.
Qed.
End SourceDeferredReassembly.
Print Assumptions SourceDeferredReassembly.run.
