(** Complete raw syntax/eta/projection support for every accepted general
    source block, including auxiliary nested recursors and final tables.
    This static theorem is independent of semantic family construction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  FormerCheckFacts ConstructorGroupFacts SourceBlockGeometry SourceResolutionStages SourceResolutionRecursors
  SourceResolutionTables SourceTablePresence SourceInstalledResolution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBlockResolution.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Module B:=InductiveBlocks.
Module R:=SourceInstalledResolution.
Theorem block:forall ops env decl raw out,checkBlock ops env decl raw=ret out->
  SourceTablePresence.Holds env->R.Holds env->R.Holds out.
Proof.
  intros ops env decl raw out accepted presence old.
  destruct(checkBlock_run _ _ _ _ _ accepted)as[hcn[hmn[q[hp ht]]]].
  unfold checkBlockPass in hp.
  apply bind_ok in hp as[[env1[cvs p]][hi hp]];apply bind_ok in hp as[[css sorts][hc hp]].
  apply bind_ok in hp as[[ctx holes][hctx hp]];apply bind_ok in hp as[[rd ms][hclasses hp]].
  apply bind_ok in hp as[[kinds[nfs st]][hpos hp]];apply bind_ok in hp as[final[hs hp]].
  inversion hp;subst q;clear hp.
  destruct(SourceResolutionStages.formers _ _ _ _ _ _ _ hmn hi presence old)as[raw1 presence1].
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hi)as[hnames[hmem[hnp hitems]]].
  assert(hlen:length(B.bs_members p)=length cvs).
  { pose proof(f_equal(@length Name)hnames)as hl;unfold B.memberNames in hl;rewrite !length_map,<-hmem in hl;lia. }
  assert(hctors:concat css=B.allCtors raw).
  { rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ hc)).
    rewrite <-map_map,SourceBlockGeometry.combine_left by lia;unfold B.allCtors;rewrite hmem;reflexivity. }
  assert(unique:Name_nodup(map(fun ca=>cv_name(fst ca))(concat css))=true)by(rewrite hctors;exact hcn).
  destruct(SourceResolutionStages.constructors _ _ _ _ _ _ unique hc presence1 raw1)as[raw2 presence2].
  destruct(checkBlockTail_run _ _ _ _ ht)as[indexSorts[recs[hidx[hrec htable]]]].
  cbn[passShape passEnv passFormers passCtors passKinds passParams passTable passReading passClasses passSorts]in hidx,hrec,htable.
  apply(SourceResolutionTables.batch _ _ _ _ htable).
  exact(SourceResolutionRecursors.installed _ _ _ _ _ _ _ _ _ _ _ hrec presence2 raw2).
Qed.
Theorem inductive:forall ops env decl np out,checkInductive ops env decl np=ret out->
  SourceTablePresence.Holds env->R.Holds env->R.Holds out.
Proof.
  intros ops env decl np out accepted presence old;destruct(checkInductive_run _ _ _ _ _ accepted)as[p[hp hb]].
  exact(block ops env decl(B.toBlockShape p)out hb presence old).
Qed.
End SourceBlockResolution.
Print Assumptions SourceBlockResolution.inductive.
