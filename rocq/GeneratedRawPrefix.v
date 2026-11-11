(** Successful generated recursor typing gives the precise raw telescope
    used by the class family: its rule prefix is exactly the closed
    parameter/motive/minor prefix, independently of recursor/class order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts OpenSyntaxFacts OpenTyping FlatTeleAcc FieldInvariants
  GeneratedPrefixClosed GeneratedMotiveReading GeneratedRecursorTypeReading GeneratedRuleSpine ClosedTelescopeDomains.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRawPrefix.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping.
Theorem checked:forall ops env g k rc incoming c cv pre,
  prefixBinders g=Some pre->genPrefix g=pre->length(genParams g)=genNumParams g->
  GeneratedPrefixClosed.SourceClosed g->GeneratedPrefixClosed.Closed(nth c(genFormerTys g)defaultExpr)->
  classRecTyOk ops env g k rc incoming c=ret cv->
  InductiveBlocks.rs_rP rc=length pre /\exists domains body,
    InductiveBlocks.stripPis(S(InductiveBlocks.rs_mI rc))(cv_type cv)=Some(domains,body) /\
    firstn(InductiveBlocks.rs_rP rc)domains=FlatTelescopeAccessibility.readFields 0 pre.
Proof.
  intros ops env g k rc incoming c cv pre prefix retained count closed former run.
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ run)
    as[target[width[major_index[named[levels[generated[validated equal]]]]]]].
  assert(prefix_width:InductiveBlocks.rs_rP rc=length pre).
  { rewrite width;exact(eq_sym(GeneratedRuleSpine.prefix_length g pre prefix count)). }
  split;[exact prefix_width|].
  assert(nofree:hasFvar(cv_type cv)=false)by(exact(proj1(proj2(proj2(proj2(proj2 validated)))))).
  destruct(GeneratedRecursorTypeReading.generated_parts g c(cv_type cv)generated)as[ifs[major[opened rebuilt]]].
  destruct(GeneratedPrefixClosed.genMajor_closed _ _ _ _ _ opened former(proj1(proj2(proj2 closed))c))
    as[index_closed major_closed].
  pose proof(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ opened)as[tail[leaf[instantiated[indices major_value]]]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ indices))as index_count.
  rewrite retained in rebuilt;rewrite rebuilt in nofree.
  assert(fields_closed:Forall GeneratedPrefixClosed.Closed(pre++map fvarTypeD ifs++[major])).
  { apply Forall_app;split;[exact(GeneratedPrefixClosed.prefix_closed g pre prefix closed)|].
    apply Forall_app;split;[exact index_closed|constructor;[exact major_closed|constructor]]. }
  pose proof(ClosedTelescopeDomains.stripped _ _ fields_closed nofree)as stripped.
  assert(full_width:S(InductiveBlocks.rs_mI rc)=length(pre++map fvarTypeD ifs++[major])).
  { rewrite major_index,prefix_width,!length_app,length_map;cbn[length];lia. }
  rewrite rebuilt,full_width,stripped; eexists _,_;split;[reflexivity|].
  rewrite prefix_width,GeneratedRecursorTypeReading.fields_append.
  rewrite <-(ConstructorFieldInvariants.readFields_length pre 0)at 1.
  rewrite firstn_app,firstn_all,Nat.sub_diag;cbn[firstn];apply app_nil_r.
Qed.
End GeneratedRawPrefix.
Print Assumptions GeneratedRawPrefix.checked.
