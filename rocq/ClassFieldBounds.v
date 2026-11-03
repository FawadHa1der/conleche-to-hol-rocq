(** Executed class checks preserve the motive-reader bounds through the
    selected minor, every constructor field, and class normal-form
    attachment. Recursive targets therefore use actual class entries. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenSyntaxFacts ClassReadBounds ClassCtorFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ClassFieldBounds.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck ClassReadBounds OpenSyntaxFacts.
Lemma filterMap_In:forall A D(f:A->option D)xs y,In y(filterMap f xs)<->exists x,In x xs /\ f x=Some y.
Proof.
  intros A D f xs;induction xs as[|x xs ih];intro y;[simpl;split;[contradiction|intros[z[hz _]];contradiction]|].
  cbn[filterMap];destruct(f x)as[v|]eqn:hx.
  - simpl;rewrite ih;split.
    + intros[<-|[z[hz hf]]];[exists x;split;[left;reflexivity|exact hx]|exists z;split;[right;exact hz|exact hf]].
    + intros[z[[<-|hz]hf]];[rewrite hx in hf;inversion hf;left;reflexivity|right;exists z;auto].
  - rewrite ih;split.
    + intros[z[hz hf]];exists z;split;[right;exact hz|exact hf].
    + intros[z[[<-|hz]hf]];[congruence|exists z;auto].
Qed.
Theorem classMinorSlot_read:forall rd c ctor pos ihs,
  classMinorSlot rd c ctor=ret(pos,ihs)->nth_error(readSlots rd)pos=Some(Minor c ctor ihs).
Proof.
  intros rd c ctor pos ihs hr;unfold classMinorSlot in hr.
  match type of hr with context[filterMap ?f ?xs]=>remember(filterMap f xs)as ys eqn:hy end.
  destruct ys as[|[q qs]ys];try discriminate;destruct ys;try discriminate;inversion hr;subst q qs.
  assert(hin:In(pos,ihs)(filterMap(fun s=>match nth_error(readSlots rd)s with
    Some(Minor c' ctor' ihs')=>if(c'=?c)&&Name_eqb ctor' ctor then Some(s,ihs')else None|_=>None end)(seq 0(length(readSlots rd)))))by(rewrite <-hy;left;reflexivity).
  apply filterMap_In in hin as[s[hs hslot]].
  destruct(nth_error(readSlots rd)s)as[[key|c' ctor' ihs']|]eqn:he;try discriminate.
  destruct((c'=?c)&&Name_eqb ctor' ctor)eqn:hcond;try discriminate.
  inversion hslot;subst s ihs';apply andb_true_iff in hcond as[hc hn];apply Nat.eqb_eq in hc;apply Name_eqb_eq in hn;subst;exact he.
Qed.
Theorem classMinorSlot_bound:forall rd c ctor pos ihs n,
  Forall(SlotBound n)(readSlots rd)->classMinorSlot rd c ctor=ret(pos,ihs)->c<n /\ Forall(fun q=>snd q<n)ihs.
Proof.
  intros rd c ctor pos ihs n hs hr;rewrite Forall_forall in hs.
  exact(hs(Minor c ctor ihs)(nth_error_In _ _(classMinorSlot_read rd c ctor pos ihs hr))).
Qed.
Definition FieldBound n kind:=match kind with FieldOrdinary=>True|FieldRecursive t _=>t<n end.
Theorem classFieldsOf_bounds:forall p ihs i fs ks n,
  classFieldsOf p ihs i fs=ret ks->Forall(fun q=>snd q<n)ihs->length ks=length fs /\ Forall(FieldBound n)ks.
Proof.
  intros p ihs i fs;revert i;induction fs as[|f fs ih];intros i ks n hr hbound;cbn[classFieldsOf]in hr.
  - inversion hr;split;[reflexivity|constructor].
  - apply bind_ok in hr as[k[hk hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst ks.
    destruct(ih(S i)rest n hrest hbound)as[hlen hb];split;[simpl;lia|constructor;[|exact hb]].
    destruct(nestOcc(InductiveBlocks.memberNames p)0 0(fvarTypeD f))eqn:ho;
      destruct(filter(fun q=>fst q=?i)ihs)as[|[idx t]matches]eqn:hfilter;try discriminate.
    + destruct matches;try discriminate;inversion hk;subst k.
      assert(hin:In(idx,t)(filter(fun q=>fst q=?i)ihs))by(rewrite hfilter;left;reflexivity).
      apply filter_In in hin as[hin _].
      rewrite Forall_forall in hbound;exact(hbound(idx,t)hin).
    + inversion hk;exact I.
Qed.
Theorem classCtorOf_bounds:forall ops env p tys rd ms c ca x,
  Forall(SlotBound(length ms))(readSlots rd)->classCtorOf ops env p tys rd ms c ca=ret x->
  c<length ms /\ length(ctorKinds x)=ctorNumFields x /\ Forall(FieldBound(length ms))(ctorKinds x).
Proof.
  intros ops env p tys rd ms c ca x hs hr.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hr)as[e0[pos[ihs[fvs[tail[ks[tyd hread]]]]]]].
  destruct hread as[he[hctor[hminor[hopen[hfields[hagree[hdecl ->]]]]]]].
  destruct(classMinorSlot_bound rd c _ pos ihs(length ms)hs hminor)as[hc hi].
  destruct(classFieldsOf_bounds p ihs 0 fvs ks(length ms)hfields hi)as[hlen hb].
  destruct(openPisAtFvars_vars _ _ _ _ _ hopen)as[hfv hvars];cbn[ctorKinds ctorNumFields];split;[exact hc|split;[lia|exact hb]].
Qed.
Lemma resultMapM_length:forall A D(f:A->Result D)xs ys,resultMapM f xs=ret ys->length ys=length xs.
Proof.
  intros A D f xs;induction xs;intros ys hr;cbn[resultMapM]in hr.
  - inversion hr;reflexivity.
  - apply bind_ok in hr as[y[hy hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst;cbn[length];f_equal;exact(IHxs rest hrest).
Qed.
Lemma classMajors_length:forall ops env p ctors pfvs keys ms,
  classMajors ops env p ctors pfvs keys=ret ms->length ms=length keys.
Proof.
  intros ops env p ctors pfvs keys;induction keys;intros ms hr;cbn[classMajors]in hr.
  - inversion hr;reflexivity.
  - apply bind_ok in hr as[m[hm hr]];apply bind_ok in hr as[[] [hp hr]];apply bind_ok in hr as[rest[hrest hr]].
    inversion hr;subst;cbn[length];f_equal;exact(IHkeys rest hrest).
Qed.
Theorem checked_bounds:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->
  length ms=length(classes rd) /\ Forall(SlotBound(length ms))(readSlots rd) /\ Forall(fun c=>c<length ms)(readClasses rd).
Proof.
  intros ops env p params ctors rd ms hr;unfold checkBlockClasses in hr.
  apply bind_ok in hr as[rd'[hread hr]];apply bind_ok in hr as[keys[hkeys hr]];
    apply bind_ok in hr as[majors[hmaj hr]];apply bind_ok in hr as[[] [hg hr]];inversion hr;subst.
  apply unwrap_ok in hread;pose proof(classRead_bound _ _ _ _ hread)as hb.
  pose proof(resultMapM_length _ _ _ _ _ hkeys)as hk;pose proof(classMajors_length _ _ _ _ _ _ _ hmaj)as hm.
  rewrite hm,hk;auto.
Qed.
Theorem classesNfs_length:forall ops env p tys tbl ms out,
  classesNfs ops env p tys tbl ms=ret out->length out=length ms.
Proof.
  intros ops env p tys tbl ms;induction ms;intros out hr;cbn[classesNfs]in hr.
  - inversion hr;reflexivity.
  - apply bind_ok in hr as[es[he hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst;cbn[length];f_equal;exact(IHms rest hrest).
Qed.
Theorem checked_constructor_bounds:forall ops env p params ctors rd ms tys tbl out c ca x,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->classesNfs ops env p tys tbl ms=ret out->
  classCtorOf ops env p tys rd out c ca=ret x->
  c<length out /\ length(ctorKinds x)=ctorNumFields x /\
  forall i t tele,nth_error(ctorKinds x)i=Some(FieldRecursive t tele)->exists m,nth_error out t=Some m.
Proof.
  intros ops env p params ctors rd ms tys tbl out c ca x hchecked hnfs hctor.
  destruct(checked_bounds _ _ _ _ _ _ _ hchecked)as[hlen[hs hr]].
  rewrite <-(classesNfs_length _ _ _ _ _ _ _ hnfs)in hs.
  destruct(classCtorOf_bounds _ _ _ _ _ _ _ _ _ hs hctor)as[hc[hk hb]];split;[exact hc|split;[exact hk|]].
  intros i t tele hi;rewrite Forall_forall in hb;specialize(hb _ (nth_error_In _ _ hi)).
  exists(nth t out defaultMajor);apply nth_error_nth';exact hb.
Qed.
End ClassFieldBounds.
Print Assumptions ClassFieldBounds.checked_constructor_bounds.
