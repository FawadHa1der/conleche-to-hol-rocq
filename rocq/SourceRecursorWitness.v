(** Exact run witnesses for the generated recursor stage. The generator
    fields, original checked stream, prefix, type checks and rule checks
    are extracted from genRecCheck itself, preserving its source guards. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity
  BlockRecursor BlockRecCheck BlockRecursorFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRecursorWitness.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Lemma stream:forall ops env recs out,classStreamRecs ops env recs=ret out->out=map B.rs_cvR recs.
Proof.
  intros ops env recs;induction recs;intros out hr;cbn[classStreamRecs]in hr.
  - inversion hr;reflexivity.
  - apply bind_ok in hr as[[][hc hr]];apply bind_ok in hr as[rest[ht hr]];inversion hr;subst out.
    cbn[map];f_equal;exact(IHrecs rest ht).
Qed.
Lemma prefix:forall g pre,prefixBinders(genWithPrefix g pre)=prefixBinders g.
Proof. intros g pre;destruct g;reflexivity. Qed.
Record Facts ops env p nested params tbl rd initial cvs block out g pre gens:Prop:={
  pins:targetRecPins p block=ret tt;
  original:classStreamRecs ops env(B.bs_recs p)=ret(map B.rs_cvR(B.bs_recs p));
  nonempty:(0<?B.blockK p)=true;
  elimination:negb(B.bs_large p&&negb(blockLargeElimAllowed p
    (nested||existsb(fun m=>negb(isSome(majorMember m)))initial)))=true;
  parameters:genParams g=params;
  parameter_count:genNumParams g=B.bs_nP p;
  slots:genSlots g=readSlots rd;
  level:genElim g=structElimLevel(B.bs_elim p)(B.bs_large p);
  normals:classesNfs ops env p(map cv_type cvs)tbl initial=ret(genClasses g);
  constructors:classesCtors ops env p(map cv_type cvs)rd(genClasses g)0(genClasses g)=ret(genCtors g);
  minor_count:(length(filter isMinor(readSlots rd))=?fold_right Nat.add 0(map(@length ClassCtor)(genCtors g)))=true;
  formers:resultMapM(classFormerTy env cvs)(genClasses g)=ret(genFormerTys g);
  prefix_run:prefixBinders g=Some pre;
  prefix_value:genPrefix g=pre;
  types:classRecTysOk ops env g(B.blockK p)(B.bs_recs p)(map B.rs_cvR(B.bs_recs p))(readClasses rd)=ret gens;
  rules:classRecsRulesOk ops env(classFeR p(genClasses g)gens(readClasses rd)env)g
    (classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out
}.
Theorem extract:forall ops env p nested params tbl rd initial cvs block out,
  genRecCheck ops env p nested params tbl rd initial cvs block=ret out->
  exists g pre gens,Facts ops env p nested params tbl rd initial cvs block out g pre gens.
Proof.
  intros ops env p nested params tbl rd initial cvs block out hr;unfold genRecCheck in hr.
  apply bind_ok in hr as[[][hp hr]];apply bind_ok in hr as[cvs'[hs hr]].
  pose proof(stream _ _ _ _ hs)as he;subst cvs'.
  apply bind_ok in hr as[[][hk hr]];apply bind_ok in hr as[[][helim hr]].
  apply bind_ok in hr as[ms[hm hr]];apply bind_ok in hr as[cs[hc hr]].
  apply bind_ok in hr as[[][hcount hr]];apply bind_ok in hr as[tys[ht hr]].
  apply bind_ok in hr as[pre[hpre hr]];apply bind_ok in hr as[gens[hgens hr]].
  apply guard_ok in hk as[hk _];apply guard_ok in helim as[helim _];apply guard_ok in hcount as[hcount _].
  apply unwrap_ok in hpre.
  exists(genWithPrefix(mkClassGen(B.bs_nP p)params ms tys(readSlots rd)cs(structElimLevel(B.bs_elim p)(B.bs_large p))[])pre),pre,gens.
  constructor;try reflexivity;assumption.
Qed.
Definition OrdinaryRegime p:=B.bs_large p=false \/UniverseCompare.isNeverZero(B.bs_resSort p)=true.
Theorem ordinary_regime:forall ops env p nested params tbl rd initial cvs block out g pre gens,
  Facts ops env p nested params tbl rd initial cvs block out g pre gens->OrdinaryRegime p->
  forall phi,Level_eval phi(genElim g)=0 \/Level_eval phi(B.bs_resSort p)<>0.
Proof.
  intros ops env p nested params tbl rd initial cvs block out g pre gens hf[hl|hp]phi.
  - left;rewrite(level _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf);unfold structElimLevel;rewrite hl;reflexivity.
  - right;exact(UniverseCompare.isNeverZero_sound _ hp phi).
Qed.
End SourceRecursorWitness.
Print Assumptions SourceRecursorWitness.extract.
Print Assumptions SourceRecursorWitness.ordinary_regime.
