(** Complete pure general-block installation retains every old constant
    and old visible table lookup, while preserving distinct names. This
    permits exact deferred-prefix replay after later structure blocks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  FormerCheckFacts ConstructorGroupFacts SourceEnvironmentPrefix SourceGeneralPrefix
  BlockInstallGeometry BlockRecursorGeometry BlockTableGeometry.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBlockGeometry.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Module B:=InductiveBlocks.
Module G:=SourceGeneralPrefix.
Lemma combine_left:forall A B(xs:list A)(ys:list B),length xs<=length ys->map fst(combine xs ys)=xs.
Proof. intros A B xs;induction xs;intros[|y ys]hl;cbn[combine map];try reflexivity;[cbn[length]in hl;lia|f_equal;apply IHxs;cbn[length]in hl;lia]. Qed.
Lemma former_absent:forall ops env raw rec env1 cvs p,
  checkBlockInds ops env raw rec=ret(env1,(cvs,p))->forall n,In n(B.memberNames raw)->Env_find env n=None.
Proof.
  intros ops env raw rec env1 cvs p hr n hn.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hr)as[hnames[hmem[hnp hi]]].
  rewrite <-hnames in hn;apply in_map_iff in hn as[cv[<- hcv]];apply In_nth_error in hcv as[j hj].
  destruct(hi j cv hj)as[ms[hm[ht hs]]].
  exact(proj1(checkConstantVal_inv _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht)))))).
Qed.
Theorem block:forall ops env decl raw out,checkBlock ops env decl raw=ret out->
  G.Extends env out/\(SourceEnvironmentPrefix.Unique env->SourceEnvironmentPrefix.Unique out).
Proof.
  intros ops env decl raw out hr;destruct(checkBlock_run _ _ _ _ _ hr)as[hcn[hmn[q[hp ht]]]].
  unfold checkBlockPass in hp.
  apply bind_ok in hp as[[env1[cvs p]][hi hp]];apply bind_ok in hp as[[css sorts][hc hp]].
  apply bind_ok in hp as[[ctx holes][hctx hp]];apply bind_ok in hp as[[rd ms][hclasses hp]].
  apply bind_ok in hp as[[kinds[nfs st]][hpos hp]];apply bind_ok in hp as[final[hs hp]].
  inversion hp;subst q;clear hp.
  destruct(BlockInstallGeometry.formers _ _ _ _ _ _ _ hmn hi)as[hg1 hu1].
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hi)as[hnames[hmem[hnp hitems]]].
  assert(hlen:length(B.bs_members p)=length cvs).
  { pose proof(f_equal(@length Name)hnames)as hl;unfold B.memberNames in hl;rewrite !length_map,<-hmem in hl;lia. }
  assert(hctors:concat css=B.allCtors raw).
  { rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ hc)).
    rewrite <-map_map,combine_left by lia;unfold B.allCtors;rewrite hmem;reflexivity. }
  assert(hcu:Name_nodup(map(fun ca=>cv_name(fst ca))(concat css))=true)by(rewrite hctors;exact hcn).
  destruct(BlockInstallGeometry.constructors _ _ _ _ _ _ _ hcu hc)as[hg2 hu2].
  destruct(checkBlockTail_run _ _ _ _ ht)as[indexSorts[recs[hidx[hrec htable]]]].
  cbn[passShape passEnv passFormers passCtors passKinds passParams passTable passReading passClasses passSorts]in hidx,hrec,htable.
  destruct(BlockRecursorGeometry.generated _ _ _ _ _ _ _ _ _ _ _ hrec)as[hg3 hu3].
  split.
  - eapply BlockTableGeometry.tables;[eapply G.transitive;[exact hg1|eapply G.transitive;[exact hg2|exact hg3]]| |exact htable].
    intros m cs us hm;apply in_combine_l in hm.
    apply(former_absent _ _ _ _ _ _ _ hi);unfold B.memberNames.
    apply in_map_iff;exists m;split;[reflexivity|rewrite <-hmem;exact hm].
  - intro hu;eapply BlockTableGeometry.unique;[apply hu3,hu2,hu1;exact hu|exact htable].
Qed.
End SourceBlockGeometry.
Print Assumptions SourceBlockGeometry.block.
