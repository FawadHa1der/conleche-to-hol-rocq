(** The full executed positivity field walk yields a Pi path ending in
    a member, frame hole, actual container node, or hole-free leaf.
    Fresh and cached nested visits retain their distinct ancestor stacks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv SourcePosTree SourceFrame
  SourceFramedReading FlatPosMono ParameterContextBridge NestedPosShape OpenSyntaxFacts OpenTyping.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFieldLeaf.
Import BlockInstallation BlockPositivity NestedPositivity FlatPositivityMono.
Definition Leaf ctx prog w trees:Prop:=
  (exists i ty,getAppFn w=EFVar i ty /\ctxNumParams ctx<=i /\i<hiAt ctx 0 /\
    length(getAppArgs w)=nth(i-ctxNumParams ctx)(ctxNumIndices ctx)0 /\
    forall x,In x(getAppArgs w)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false) \/
  (exists i ty h,getAppFn w=EFVar i ty /\hiAt ctx 0<=i /\i<hiAt ctx(length prog) /\
    nth_error(rev prog)(i-hiAt ctx 0)=Some h /\
    (forall x,In x(getAppArgs w)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false) /\
    length(getAppArgs w)+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))) \/
  (exists n us np cs t,getAppFn w=EConst n us /\Name_mem n(ctxNames ctx)=false /\
    nestContainer ctx n=Some(np,cs) /\np<=length(getAppArgs w) /\
    (forall x,In x(skipn np(getAppArgs w))->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false) /\
    (forall x,In x(firstn np(getAppArgs w))->bvarBound x=0 /\fvarRange x<=hiAt ctx(length prog)) /\
    In t trees /\SourcePosTree.occurrence t=prog /\SourcePosTree.key t=mkNestKey n us(firstn np(getAppArgs w)) /\
    exists ni cty,length(getAppArgs w)=np+ni /\nestInstType ctx(hiAt ctx(length prog))(mkNestKey n us(firstn np(getAppArgs w)))=ret(ni,cty)) \/
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w=false.
Inductive Path(ctx:NestCtx)(prog:list NestHole):nat->Expr->list Expr->Expr->Prop:=
  |leaf_path:forall dep leaf,Path ctx prog dep leaf[]leaf
  |pi_path:forall dep a nf ds leaf,Scoped dep a->Scoped(S dep)nf->
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false->
    Path ctx prog(S dep)nf ds leaf->Path ctx prog dep(EForall a(abstract1 nf dep 0))(a::ds)leaf.
Section Walk.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis normal:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env dep e=ret nf->SourceFrame.Frame dep nf.
Definition Result j trees:=match j with
  |field prog dep kb e kind nf=>SourceFrame.Frame dep e->exists ds leaf,
    Path ctx prog dep nf ds leaf /\SourceFrame.Frame(dep+length ds)leaf /\Leaf ctx prog leaf trees
  |_=>True end.
Theorem derived:forall j trees,PosD ops env ctx j trees->Result j trees.
Proof.
  intros j trees deriv;induction deriv;cbn[Result];try exact I.
  - intro framed;exists[],(if nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e then w else e);split;[constructor|split].
    + rewrite Nat.add_0_r;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e);[exact(normal _ _ _ framed H)|exact framed].
    + right;right;right;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e)eqn:occ;assumption.
  - intro framed;pose proof(normal _ _ _ framed H)as pi.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ pi)as[head[scope[bound leaves]]].
    pose proof(SourceFrame.frame_open dep a b head scope bound leaves)as opened.
    destruct(IHderiv opened)as[ds[leaf[path[framed_leaf leafkind]]]].
    exists(a::ds),leaf;split.
    + apply pi_path;[exact(SourceFramedReading.scope dep a head)| |exact H1|exact path].
      apply SourceFramedReading.scope;exact(NestedPosShape.framed ops env ctx (fun dep e nf run framed=>normal dep e nf framed run)_ _ deriv opened).
    + cbn[length];replace(dep+S(length ds))with(S dep+length ds)by lia;exact(conj framed_leaf leafkind).
  - intro framed;exists[],w;split;[constructor|split;[rewrite Nat.add_0_r;exact(normal _ _ _ framed H)|]].
    left;exists i,ty;repeat split;assumption.
  - intro framed;exists[],w;split;[constructor|split;[rewrite Nat.add_0_r;exact(normal _ _ _ framed H)|]].
    right;left;exists i,ty,h;repeat split;assumption.
  - intro framed;exists[],w;split;[constructor|split;[rewrite Nat.add_0_r;exact(normal _ _ _ framed H)|]].
    right;right;left;exists n,us,np,cs,(node prog prog(mkNestKey n us(firstn np(getAppArgs w)))grp ts).
    repeat split;try assumption;try reflexivity;try(simpl;auto);try lia.
    + exact(proj1(H7 x H12)).
    + exact(proj2(H7 x H12)).
    + exists ni,cty;split;assumption.
  - intro framed;exists[],w;split;[constructor|split;[rewrite Nat.add_0_r;exact(normal _ _ _ framed H)|]].
    right;right;left;exists n,us,np,cs,(node prog[](mkNestKey n us(firstn np(getAppArgs w)))grp ts).
    repeat split;try assumption;try reflexivity;try(simpl;auto);try lia.
    + exact(proj1(H7 x H11)).
    + pose proof(proj2(H7 x H11));unfold hiAt in *;lia.
    + exists ni,cty;split;assumption.
Qed.
End Walk.
End NestedFieldLeaf.
Print Assumptions NestedFieldLeaf.derived.
