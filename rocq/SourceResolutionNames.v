(** Raw name support ignores rule metadata but retains every installed name.
    The real bare and final recursor batches have exactly the same names. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceResolveStored SourceBasisResolution BlockRecursorGeometry SourceBlockGeometry.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResolutionNames.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Lemma visible:forall cs tables n,resolved(mkEnv cs tables)n=true<->In n(map ci_name cs).
Proof.
  induction cs as[|ci cs ih];intros tables n;[cbn[resolved Env_find env_consts find_const isSome map In];split;[discriminate|contradiction]|].
  change((match(if Name_eqb(ci_name ci)n then Some ci else find_const cs n)with Some _=>true|None=>false end)=true<->
    ci_name ci=n \/In n(map ci_name cs)).
  destruct(Name_eqb(ci_name ci)n)eqn:he.
  - apply Name_eqb_eq in he;split;[intro;left;exact he|intro;reflexivity].
  - apply Name_eqb_neq in he;change(resolved(mkEnv cs tables)n=true<->ci_name ci=n \/In n(map ci_name cs));rewrite ih;tauto.
Qed.
Lemma same:forall env next,map ci_name(env_consts env)=map ci_name(env_consts next)->SourceResolveStored.Names env next.
Proof.
  intros[cs ts][cs' ts']he n hr;cbn[env_consts]in he;apply visible;rewrite <-he;apply visible in hr;exact hr.
Qed.
Lemma bare:forall rs p i env,
  map ci_name(env_consts(B.consBlockRecsBare p i rs env))=
  rev(map(fun q=>cv_name(fst q))rs)++map ci_name(env_consts env).
Proof.
  induction rs as[|[cv ni]rs ih];intros p i env;[reflexivity|].
  cbn[B.consBlockRecsBare];rewrite ih;cbn[rev map fst env_consts ci_name toConstantVal];rewrite <-app_assoc;reflexivity.
Qed.
Lemma stored:forall entries find p i env,
  map ci_name(env_consts(consBlockRecsT find p i entries env))=
  rev(map cv_name(map fst entries))++map ci_name(env_consts env).
Proof.
  intros;rewrite BlockRecursorGeometry.installed,SourceBasisResolution.constants,map_app,map_rev,BlockRecursorGeometry.names;reflexivity.
Qed.
Theorem recursors:forall p ms gens classes env entries,
  length gens<=length classes->map fst entries=gens->
  SourceResolveStored.Names(classFeR p ms gens classes env)(consBlockRecsT(Env_find env)p 0 entries env).
Proof.
  intros p ms gens classes env entries hlen hgens;apply same;unfold classFeR;rewrite bare,stored,hgens.
  f_equal;rewrite map_map.
  change(rev(map(fun q:ConstantVal*nat=>cv_name(fst q))(combine gens classes))=rev(map cv_name gens)).
  rewrite <-(map_map (@fst ConstantVal nat) cv_name (combine gens classes)).
  rewrite SourceBlockGeometry.combine_left by exact hlen;reflexivity.
Qed.
End SourceResolutionNames.
Print Assumptions SourceResolutionNames.recursors.
