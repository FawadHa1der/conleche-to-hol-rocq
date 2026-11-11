(** The full source positivity judgments, keyed by concrete container
    instantiations. This is the syntactic derivation of PosDeriv.lean;
    no monotonicity, accessibility or model law is a constructor premise.
    The run-to-derivation proof must additionally track cached frames. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPositivity.
Import BlockInstallation BlockPositivity.
Definition grpNews us ds hi(grp:list(Name*Expr)):=
  map(fun p=>mkNestHole(mkNestKey(fst p)us ds)hi)grp.
Definition grpHoles hi(grp:list(Name*Expr)):=mapIdx(fun i p=>EFVar(hi+i)(snd p))grp.
Fixpoint groupCtors ctx np names:option(list(ConstantVal*nat)):=match names with
  |[]=>Some[]
  |c::cs=>match nestContainer ctx c with
    |Some(np',ctors)=>if (np'=?np)||Nat.eqb(length ctors)0
      then option_map(app ctors)(groupCtors ctx np cs)else None
    |None=>None end end.
Definition RootOk ctx:=length(ctxParams ctx)=ctxNumParams ctx /\
  (forall x,In x(ctxParams ctx)->exists i ty,x=EFVar i ty /\i<ctxNumParams ctx) /\
  forall m,m<length(ctxNames ctx)->
    nestArity ctx(nth m(ctxNames ctx)NAnon)=ctxNumParams ctx+nth m(ctxNumIndices ctx)0.
Definition ProgScoped ctx prog:=forall i h,nth_error(rev prog)i=Some h->
  forall x,In x(keyArgs(holeKey h))->MajorPreparation.wscopedB(hiAt ctx(length prog))x=true.
Definition SeedLeaves ctx x:=forall hs,nestHoles ctx=Some hs->forall leaf,
  In leaf(MajorPreparation.fvarLeaves x)->exists a,
    In a(ctxParams ctx++hs) /\In leaf(MajorPreparation.fvarLeaves a).
Inductive PosTree:Type:=node(occ anc:list NestHole)(key:NestKey)(grp:list(Name*Expr))(kids:list PosTree).
Inductive PosJ:Type:=
  |field(prog:list NestHole)(dep kb:nat)(e:Expr)(kind:NestFieldKind)(nf:Expr)
  |tele(prog:list NestHole)(base nf j:nat)(cur:Expr)(kinds:list NestFieldKind)(nds:list Expr)(res:Expr)
  |ctors(prog:list NestHole)(hi:nat)(us:list Level)(ds:list Expr)(names:list Name)(holes:list Expr)(cs:list(ConstantVal*nat))
  |frame(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr))
  |seed(key:NestKey).
Section Derivation.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Inductive PosD:PosJ->list PosTree->Prop:=
  |pos_const:forall prog dep kb e w,
    opWhnf ops env dep e=ret w->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w=false->
    PosD(field prog dep kb e Ordinary(if nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e then w else e))[]
  |pos_pi:forall prog dep kb e a b kind nb ts,
    opWhnf ops env dep e=ret(EForall a b)->
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))(EForall a b)=true->
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false->
    PosD(field prog(S dep)(S kb)(instantiate1 b(EFVar dep a)0)kind nb)ts->
    PosD(field prog dep kb e kind(EForall a(abstract1 nb dep 0)))ts
  |pos_hole:forall prog dep kb e w i ty,
    opWhnf ops env dep e=ret w->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w=true->
    getAppFn w=EFVar i ty->ctxNumParams ctx<=i->i<hiAt ctx 0->
    length(getAppArgs w)=nth(i-ctxNumParams ctx)(ctxNumIndices ctx)0->
    (forall x,In x(getAppArgs w)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false)->
    PosD(field prog dep kb e(if kb=?0 then Recursive(i-ctxNumParams ctx)else Reflexive(i-ctxNumParams ctx))w)[]
  |pos_frame_hole:forall prog dep kb e w i ty h,
    opWhnf ops env dep e=ret w->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w=true->
    getAppFn w=EFVar i ty->hiAt ctx 0<=i->i<hiAt ctx(length prog)->
    nth_error(rev prog)(i-hiAt ctx 0)=Some h->
    (forall x,In x(getAppArgs w)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false)->
    length(getAppArgs w)+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))->
    PosD(field prog dep kb e InProgress w)[]
  |pos_cont_new:forall prog dep kb e w n us cs np ni cty grp ts,
    opWhnf ops env dep e=ret w->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w=true->
    getAppFn w=EConst n us->Name_mem n(ctxNames ctx)=false->
    nestContainer ctx n=Some(np,cs)->length(getAppArgs w)=np+ni->n<>quotName->
    (forall x,In x(skipn np(getAppArgs w))->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false)->
    (forall x,In x(firstn np(getAppArgs w))->bvarBound x=0 /\fvarRange x<=hiAt ctx(length prog))->
    (forall x,In x(firstn np(getAppArgs w))->MajorPreparation.wscopedB(hiAt ctx(length prog))x=true)->
    nestInstType ctx(hiAt ctx(length prog))(mkNestKey n us(firstn np(getAppArgs w)))=ret(ni,cty)->
    hd_error grp=Some(n,cty)->ProgScoped ctx prog->
    PosD(frame prog us(firstn np(getAppArgs w))grp)ts->
    PosD(field prog dep kb e(Nested(negb(kb=?0)))w)
      [node prog prog(mkNestKey n us(firstn np(getAppArgs w)))grp ts]
  |pos_cont_hit:forall prog dep kb e w n us cs np ni cty grp ts,
    opWhnf ops env dep e=ret w->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w=true->
    getAppFn w=EConst n us->Name_mem n(ctxNames ctx)=false->
    nestContainer ctx n=Some(np,cs)->length(getAppArgs w)=np+ni->n<>quotName->
    (forall x,In x(skipn np(getAppArgs w))->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false)->
    (forall x,In x(firstn np(getAppArgs w))->bvarBound x=0 /\fvarRange x<=hiAt ctx 0)->
    (forall x,In x(firstn np(getAppArgs w))->MajorPreparation.wscopedB(hiAt ctx 0)x=true)->
    nestInstType ctx(hiAt ctx(length prog))(mkNestKey n us(firstn np(getAppArgs w)))=ret(ni,cty)->
    In n(map fst grp)->PosD(frame[]us(firstn np(getAppArgs w))grp)ts->
    PosD(field prog dep kb e(Nested(negb(kb=?0)))w)
      [node prog[](mkNestKey n us(firstn np(getAppArgs w)))grp ts]
  |pos_frame:forall prog us ds grp cs ts,
    grp<>[]->Name_mem(fst(hd(NAnon,ESort LZero)grp))(ctxNames ctx)=false->
    fst(hd(NAnon,ESort LZero)grp)<>quotName->
    (exists cs,nestContainer ctx(fst(hd(NAnon,ESort LZero)grp))=Some(length ds,cs))->
    NoDup(map fst grp)->
    (forall p,In p grp->exists ni,nestInstType ctx(hiAt ctx(length prog))(mkNestKey(fst p)us ds)=ret(ni,snd p))->
    (forall p,In p(tl grp)->Name_mem(fst p)(nestBlockOf ctx(fst(hd(NAnon,ESort LZero)grp)))=true)->
    map fst grp=fst(hd(NAnon,ESort LZero)grp)::nestFrameMates ctx(fst(hd(NAnon,ESort LZero)grp))->
    groupCtors ctx(length ds)(map fst grp)=Some cs->
    (exists ty,opInfer ops env(hiAt ctx(length prog))(mkAppN(EConst(fst(hd(NAnon,ESort LZero)grp))us)ds)=ret ty)->
    PosD(ctors(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
      (hiAt ctx(length prog)+length grp)us ds(map fst grp)(grpHoles(hiAt ctx(length prog))grp)cs)ts->
    PosD(frame prog us ds grp)ts
  |pos_ctors_nil:forall prog hi us ds names holes,PosD(ctors prog hi us ds names holes[])[]
  |pos_ctors_cons:forall prog hi us ds names holes cv nf cs crest ty sv ks nds cur ts rest,
    Name_nodup(cv_lparams cv)=true->
    nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
    opInfer ops env hi crest=ret ty->opEnsureSort ops env hi ty=ret sv->
    PosD(tele prog hi nf 0 crest ks nds cur)ts->
    existsb(fun i=>negb(kindOrdinary(nth i ks Ordinary))&&structUsedLater(closeTelescope nds hi cur)0 i)(seq 0 nf)=false->
    nestResHead cur=true->
    forallb(fun x=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)hi x))(getAppArgs cur)=true->
    PosD(ctors prog hi us ds names holes cs)rest->
    PosD(ctors prog hi us ds names holes((cv,nf)::cs))(ts++rest)
  |pos_tele_nil:forall prog base j cur,PosD(tele prog base 0 j cur[][]cur)[]
  |pos_tele_cons:forall prog base nf j a b kind nd ks nds res ts rest,
    PosD(field prog(base+j)0 a kind nd)ts->
    PosD(tele prog base nf(S j)(instantiate1 b(EFVar(base+j)a)0)ks nds res)rest->
    PosD(tele prog base(S nf)j(EForall a b)(kind::ks)(nd::nds)res)(ts++rest)
  |pos_seed:forall n us ds cs grp ts,
    Name_mem n(ctxNames ctx)=false->n<>quotName->nestContainer ctx n=Some(length ds,cs)->
    (forall x,In x ds->bvarBound x=0 /\fvarRange x<=hiAt ctx 0)->
    (forall x,In x ds->MajorPreparation.wscopedB(hiAt ctx 0)x=true)->
    (forall x,In x ds->SeedLeaves ctx x)->In n(map fst grp)->
    PosD(frame[]us ds grp)ts->PosD(seed(mkNestKey n us ds))[node[][](mkNestKey n us ds)grp ts].
End Derivation.
End NestedPositivity.
