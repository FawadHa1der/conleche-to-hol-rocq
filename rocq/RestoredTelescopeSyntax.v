(** Exact reopening of restored retained telescopes. New field variables
    may have a different base from the positivity walk, even overlapping
    the old range. Substitution is performed after closing; the proof does
    not identify domains by injectivity of semantic dependent products. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenTyping
  FlatPosMono U4Slots RestoredCtorReading.
Import ListNotations.
Unset Implicit Arguments.
Module RestoredTelescopeSyntax.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Definition update(f:nat->option Expr)d v i:=if i=?d then Some v else f i.
Definition ClosedImages(f:nat->option Expr):=forall i e,f i=Some e->bvarBound e=0.
Lemma instantiate1_closed:forall e v k,bvarBound e<=k->instantiate1 e v k=e.
Proof.
  induction e;intros v k hb;cbn[bvarBound]in hb;cbn[instantiate1];try reflexivity.
  - assert(hne:(n=?k)=false)by(apply Nat.eqb_neq;lia);assert(hlo:(k <? n)=false)by(apply Nat.ltb_ge;lia);rewrite hne,hlo;reflexivity.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2|apply IHe3];lia.
  - f_equal;apply IHe;lia.
Qed.
Lemma update_closed:forall f d v,ClosedImages f->bvarBound v=0->ClosedImages(update f d v).
Proof. intros f d v hf hv i e he;unfold update in he;destruct(i=?d);[inversion he;subst;exact hv|exact(hf i e he)]. Qed.
Theorem reopen_replace:forall e f d k v,ClosedImages f->bvarBound e<=k->
  instantiate1(replaceFVars f(abstract1 e d k))v k=replaceFVars(update f d v)e.
Proof.
  induction e;intros f d k v hf hb;cbn[bvarBound]in hb;cbn[abstract1 replaceFVars instantiate1];try reflexivity.
  - assert(hne:(n=?k)=false)by(apply Nat.eqb_neq;lia);assert(hlo:(k <? n)=false)by(apply Nat.ltb_ge;lia);rewrite hne,hlo;reflexivity.
  - unfold update;destruct(n=?d)eqn:hn.
    + cbn[replaceFVars instantiate1];rewrite Nat.eqb_refl;reflexivity.
    + cbn[replaceFVars];destruct(f n)as[h|]eqn:hh;[apply instantiate1_closed;rewrite(hf n h hh);lia|reflexivity].
  - f_equal;[apply IHe1|apply IHe2];try exact hf;lia.
  - f_equal;[apply IHe1|apply IHe2];try exact hf;lia.
  - f_equal;[apply IHe1|apply IHe2];try exact hf;lia.
  - f_equal;[apply IHe1|apply IHe2|apply IHe3];try exact hf;lia.
  - f_equal;apply IHe;[exact hf|lia].
Qed.
Fixpoint imagesAfter f dep xs:=match xs with []=>f|x::xs=>imagesAfter(update f dep x)(S dep)xs end.
Fixpoint openedDomains f dep fs xs:=match fs,xs with
  |a::fs,x::xs=>replaceFVars f a::openedDomains(update f dep x)(S dep)fs xs
  |_,_=>[]end.
Theorem targetPiDomsWith_restored:forall fs dep leaf f xs,
  ConstructorU4Slots.FieldsScoped dep fs->Scoped(dep+length fs)leaf->ClosedImages f->
  length xs=length fs->Forall(fun x=>bvarBound x=0)xs->
  targetPiDomsWith xs(replaceFVars f(closeTelescope fs dep leaf))=Some(openedDomains f dep fs xs).
Proof.
  induction fs as[|a fs ih];intros dep leaf f xs hfs hl hf hlen hxs;destruct xs as[|x xs];try discriminate;[reflexivity|].
  destruct hfs as[ha hfs];inversion hxs as[|? ? hx hxs'];subst.
  assert(hscope:Scoped(S dep)(closeTelescope fs(S dep)leaf)).
  { apply RestoredCtorReading.closed_telescope_scope;[exact hfs|replace(S dep+length fs)with(dep+length(a::fs))by(simpl;lia);exact hl]. }
  cbn[targetPiDomsWith replaceFVars closeTelescope openedDomains].
  rewrite reopen_replace by(exact hf||destruct hscope as[_ hb];lia).
  rewrite(ih(S dep)leaf(update f dep x)xs hfs ltac:(replace(S dep+length fs)with(dep+length(a::fs))by(simpl;lia);exact hl)
    (update_closed f dep x hf hx)ltac:(simpl in hlen;lia)hxs');reflexivity.
Qed.
Theorem instPisWith_restored:forall fs dep leaf f xs,
  ConstructorU4Slots.FieldsScoped dep fs->Scoped(dep+length fs)leaf->ClosedImages f->
  length xs=length fs->Forall(fun x=>bvarBound x=0)xs->
  instPisWith xs(replaceFVars f(closeTelescope fs dep leaf))=Some(replaceFVars(imagesAfter f dep xs)leaf).
Proof.
  induction fs as[|a fs ih];intros dep leaf f xs hfs hl hf hlen hxs;destruct xs as[|x xs];try discriminate;[reflexivity|].
  destruct hfs as[ha hfs];inversion hxs as[|? ? hx hxs'];subst.
  assert(hscope:Scoped(S dep)(closeTelescope fs(S dep)leaf)).
  { apply RestoredCtorReading.closed_telescope_scope;[exact hfs|replace(S dep+length fs)with(dep+length(a::fs))by(simpl;lia);exact hl]. }
  cbn[instPisWith replaceFVars closeTelescope imagesAfter].
  rewrite reopen_replace by(exact hf||destruct hscope as[_ hb];lia).
  apply ih;[exact hfs|replace(S dep+length fs)with(dep+length(a::fs))by(simpl;lia);exact hl|
    apply update_closed;assumption|simpl in hlen;lia|exact hxs'].
Qed.
Theorem openedDomains_length:forall fs dep f xs,length xs=length fs->length(openedDomains f dep fs xs)=length fs.
Proof. induction fs;intros dep f[|x xs]hl;try discriminate;[reflexivity|cbn[openedDomains length];f_equal;apply IHfs;simpl in hl;lia]. Qed.
Theorem openedDomains_nth:forall fs dep f xs,length xs=length fs->forall j a,nth_error fs j=Some a->
  nth_error(openedDomains f dep fs xs)j=Some(replaceFVars(imagesAfter f dep(firstn j xs))a).
Proof.
  induction fs as[|a fs ih];intros dep f xs hl j a' hj;[destruct j;discriminate|].
  destruct xs as[|x xs];[discriminate|];destruct j as[|j];cbn[nth_error]in hj.
  - inversion hj;reflexivity.
  - cbn[openedDomains nth_error firstn imagesAfter];apply ih;[simpl in hl;lia|exact hj].
Qed.
End RestoredTelescopeSyntax.
Print Assumptions RestoredTelescopeSyntax.targetPiDomsWith_restored.
Print Assumptions RestoredTelescopeSyntax.instPisWith_restored.
