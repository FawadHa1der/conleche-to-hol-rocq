(** Finite source-hole supports give accessibility of the actual indexed
    constructor operator. Bounds are collected over the finite constructor
    table, and ill-fitting hole applications are discharged by their real
    curried value semantics. No accessibility oracle is introduced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  HoleMono HoleAcc HoleFrame IndexedCtor IndexedCtorAccess FiniteUniformBounds.
Import ListNotations.
Unset Implicit Arguments.
Module IndexedSupportAssembly.
Section Assembly.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)
  (w k:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)
  (fields results:nat->list(list Expr)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation q:=(MemberHoleFrames.MemberQ k ids).
Definition Constructor m j A:=forall X,Tuples.InTupleSpace C M w k indices X->forall fs xs,
  nth_error(fields m)j=Some fs->HoleMonotonicity.SpineFit cval env phi(frame X)fs xs->
  exists B(g:V->HoleAccessibility.Occ),Families.Subset C B A/\
    (forall b,P.mem C b B->HoleAccessibility.Adm q(g b)/\HoleAccessibility.Holds C M H(frame X)(g b))/\
    forall Y,Tuples.InTupleSpace C M w k indices Y->
      (forall b,P.mem C b B->HoleAccessibility.Holds C M H(frame Y)(g b))->
      HoleMonotonicity.SpineFit cval env phi(frame Y)fs xs.
Lemma enlarge:forall m j A B,Families.Subset C A B->Constructor m j A->Constructor m j B.
Proof.
  intros m j A B inclusion supports X typed fs xs selected fit.
  destruct(supports X typed fs xs selected fit)as[S[g[bounded rest]]].
  exists S,g;split;[intros b member;apply inclusion;apply bounded;exact member|exact rest].
Qed.
Definition entries:=flat_map(fun m=>map(fun j=>(m,j))(seq 0(length(fields m))))(seq 0 k).
Lemma selected:forall m j,In(m,j)entries<->m<k/\j<length(fields m).
Proof.
  intros m j;unfold entries;rewrite in_flat_map;split.
  - intros[c[member chosen]];apply in_seq in member;apply in_map_iff in chosen as[i[equal chosen]].
    inversion equal;subst c i;apply in_seq in chosen;lia.
  - intros[member ctor];exists m;split;[apply in_seq;lia|apply in_map;apply in_seq;lia].
Qed.
Theorem collect:(forall m j,m<k->j<length(fields m)->exists A,HoleAccessibility.SmallAt C M w A/\Constructor m j A)->
  exists A,HoleAccessibility.SmallAt C M w A/\forall m j,m<k->j<length(fields m)->Constructor m j A.
Proof.
  intro constructors.
  destruct(FiniteUniformBounds.collect C M H w(fun _ _:unit=>True)
    (fun p (A:unit->V)=>Constructor(fst p)(snd p)(A tt))
    ltac:(intros[m j]A B inclusion supports;exact(enlarge m j(A tt)(B tt)(inclusion tt)supports))entries
    ltac:(intros[m j]inside;apply selected in inside as[member ctor];
      destruct(constructors m j member ctor)as[A[small support]];exists(fun _:unit=>A);
      split;[intro unit;exact small|split;[intros rho rho' related;reflexivity|exact support]]))as[A[small[invariant all]]].
  exists(A tt);split;[apply small|intros m j member ctor;exact(all(m,j)(proj2(selected m j)(conj member ctor)))].
Qed.
Hypothesis result_agreement:forall m j,m<k->j<length(fields m)->forall X Y,
  Tuples.InTupleSpace C M w k indices X->Tuples.InTupleSpace C M w k indices Y->forall xs,
  HoleMonotonicity.SpineFit cval env phi(frame X)(nth j(fields m)[])xs->
  HoleMonotonicity.SpineFit cval env phi(frame Y)(nth j(fields m)[])xs->forall e,In e(nth j(results m)[])->
  interp cval env phi(HoleMonotonicity.consList xs(frame X))e=
    interp cval env phi(HoleMonotonicity.consList xs(frame Y))e.
Theorem accessible:forall A,
  (forall m j,m<k->j<length(fields m)->Constructor m j A)->
  IndexedConstructorAccess.FitAcc C M H cval env phi w k u indices frame fields results A.
Proof.
  intros A constructors X typed m t j fs xs member index[chosen[fit value]].
  assert(ctor:j<length(fields m))by(apply nth_error_Some;rewrite chosen;discriminate).
  assert(equal:nth j(fields m)[]=fs)by(apply nth_error_nth;exact chosen).
  destruct(constructors m j member ctor X typed fs xs chosen fit)as[B[g[bounded[items keep]]]].
  set(valid:=fun b=>MemberHoleFrames.FitsOcc C M H cval env phi k ids params(g b)).
  exists(P.sep C M B valid),(fun b=>MemberHoleFrames.occOf C M k u(g b));split.
  - intros b belongs;apply(P.mem_sep M H)in belongs as[belongs correct];exact(bounded b belongs).
  - split.
    + intros b belongs;apply(P.mem_sep M H)in belongs as[belongs correct].
      exact(MemberHoleFrames.inTup_occOf C M H cval env phi k u ids params X(g b)(proj1(items b belongs))correct(proj2(items b belongs))).
    + intros Y typed' held.
      assert(fit':HoleMonotonicity.SpineFit cval env phi(frame Y)fs xs).
      { apply(keep Y typed');intros b belongs;destruct(P.decide M(valid b))as[correct|invalid].
        - apply(MemberHoleFrames.holds_of_inTup C M H cval env phi k u ids params Y(g b));
            [exact(proj1(items b belongs))|exact correct|apply held;apply(P.mem_sep M H);auto].
        - exact(MemberHoleFrames.holds_of_nofit C M H cval env phi w k u ids params X Y typed typed'(g b)
            (proj1(items b belongs))invalid(proj2(items b belongs))). }
      split;[exact chosen|split;[exact fit'|]].
      unfold IndexedConstructors.indexValue in *.
      assert(readings:map(interp cval env phi(HoleMonotonicity.consList xs(frame X)))(nth j(results m)[])=
        map(interp cval env phi(HoleMonotonicity.consList xs(frame Y)))(nth j(results m)[])).
      { apply map_ext_in;intros e inside;apply(result_agreement m j member ctor X Y typed typed' xs);
          rewrite ?equal;assumption. }
      unfold ST in readings;rewrite <-readings;exact value.
Qed.
Theorem finite_accessible:
  (forall m j,m<k->j<length(fields m)->exists A,HoleAccessibility.SmallAt C M w A/\Constructor m j A)->
  exists A,HoleAccessibility.SmallAt C M w A/\IndexedConstructorAccess.FitAcc C M H cval env phi w k u indices frame fields results A.
Proof. intro constructors;destruct(collect constructors)as[A[small support]];exists A;split;[exact small|apply accessible;exact support]. Qed.
End Assembly.
End IndexedSupportAssembly.
Print Assumptions IndexedSupportAssembly.finite_accessible.
