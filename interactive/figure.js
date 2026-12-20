'use strict';
function createGuide($,element,jump,root){
  const fmt = n => String(n).replace('-', '−');
  const names = ['r₁','r₂','r₃','−c₁','−c₂','−c₃'];
  const steps = {
    graph: [
      ['Find the floor','Nine clocks sit on a grid. Neighbours in a common row or column attract, the rest repel. The tenth attracts all nine. Their signed matrix satisfies \\(C^2=9I\\). A vector of ten unit phases has squared length 10, so \\(E=-z^*Cz/2\\) is at least −15. Equality means \\(Cz=3z\\).','phaseEnergy_eq_neg_fifteen_iff'],
      ['Stay on the floor','Reverse one row (rᵢ) or column (cⱼ). Flipping every sign gives the same state up to rotation, so we use −cⱼ for columns. Any two such sign vectors \\(s_a,s_b\\) lie in the +3 eigenspace. Combine them a quarter turn apart.','phaseEnergy_quadratureCircle'],
      ['Account for every path','The converse uses the grid. Every +3 eigenvector has cell entries of the form \\(a_i+b_j\\). If both lists vary, their differences are perpendicular. The four possible sums form a rectangle on the unit circle, giving a row sign and a column sign. If only one list varies, two of its three values are opposite after fixing the apex.','groundState_onCircle'],
      ['Count the arcs','Any five sign vectors are independent. Two distinct pair spans can therefore meet away from zero only on a shared sign line. Each of the 15 circles splits at its two binary states. That leaves 30 open arcs.','groundStateLocus_decomposition']
    ],
    bridge: [
      ['Split the ten clocks','Write rᵢ for a reversed row and −cⱼ for a reversed column with every sign flipped. The two oriented signs agree at four clocks and disagree at six. Reverse the negative entries of the first sign. The two groups now rotate in opposite directions, with relative angle \\(2τ\\).','agreementSet_card'],
      ['Square the coupling','Only the cross terms between groups acquire the factor \\(c=\\cos(2τ)\\). The diagonal and off-diagonal parts anticommute, so the mixed terms vanish when we square the switched coupling. With \\(G\\) the square of its unscaled off-diagonal part,','switchedCoupling_cos_two_mul_sq'],
      ['Read off the rates','The paper reduces three coupled pairs of directions to two-dimensional blocks. The normal rates are \\(3±\\sqrt{1+8\\cos^2(2τ)}\\), three of each, and 6 twice. Common rotation and motion along the arc account for the other two directions.','Halmos:two-subspaces'],
      ['Approach a junction','At the midpoint the three slow rates are 2. At either end they fall to zero. The arc alone no longer describes the soft directions. The next step is to measure the quartic energy near the junction.','lem:comparison']
    ]
  };
  let a=0, b=1, side=1, next=0, chapter;
  const angles = Array.from({length:6},(_,i)=>Math.PI*i/3-Math.PI/2);
  const points = angles.map(t=>[148+109*Math.cos(t),150+109*Math.sin(t)]);
  function arc(i,j,s) {
    const [x,y]=points[i], [u,v]=points[j], scale=s*24/Math.hypot(u-x,v-y);
    const h=(x+u)/2-(v-y)*scale, k=(y+v)/2+(u-x)*scale;
    return {path:'M'+x+' '+y+' Q'+h+' '+k+' '+u+' '+v,
      at:t=>[(1-t)**2*x+2*t*(1-t)*h+t*t*u,(1-t)**2*y+2*t*(1-t)*k+t*t*v]};
  }
  function sign(i,j) {
    const reverse = j>0 && (i<3 ? Math.floor((j-1)/3)===i : (j-1)%3===i-3);
    return (reverse?-1:1)*(i<3?1:-1);
  }
  let afterDraw;
  function draw() {
    const bridge=chapter==='bridge', deg=+$('travel').value, t=deg/180, tau=side*t*Math.PI/2;
    let svg='';
    if(!bridge){
      for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(const s of [1,-1])
        svg+='<path class="edge" d="'+arc(i,j,s).path+'"/>';
      for(const s of [-side,side]) svg+='<path class="chosen '+(s===side?'active':'')+'" d="'+arc(a,b,s).path+'"/>';
      const [x,y]=arc(a,b,side).at(t);
      points.forEach(([u,v],i)=>{
        const tx=148+136*Math.cos(angles[i]),ty=150+136*Math.sin(angles[i])+7+(i===5?-7:i===4?7:0);
        svg+='<circle cx="'+u+'" cy="'+v+'" r="9" fill="var(--blue)"/><text x="'+tx+'" y="'+ty+'">'+names[i]+'</text>';
      });
      svg+='<circle cx="'+x+'" cy="'+y+'" r="8" fill="var(--rust)" stroke="var(--paper)" stroke-width="2"/>';
    }else{
      const gap=Math.sqrt(1+8*Math.cos(2*tau)**2);
      [3-gap,3+gap,6].forEach((v,i)=>{
        const y=29+94*i;
        svg+='<text x="12" y="'+y+'" style="text-anchor:start">'+['λ− × 3','λ+ × 3','6 × 2'][i]+'</text><text x="251" y="'+y+'">'+v.toFixed(2)+'</text>';
        for(let j=0;j<(i===2?2:3);j++)svg+='<path d="M12 '+(y+17+j*15)+'h260" stroke="var(--rule)" stroke-width="8"/><path d="M12 '+(y+17+j*15)+'h'+260*v/6+'" stroke="var(--'+(i?'blue':'rust')+')" stroke-width="8"/>';
      });
    }
    // Nine cells and the apex. Display z itself, without removing a common rotation.
    for(let j=0;j<10;j++){
      const x=j?372+(j-1)%3*86:458, y=j?115+Math.floor((j-1)/3)*78:37;
      const p=sign(a,j),q=sign(b,j),color=p===q?'blue':'rust';
      const turn=Math.atan2(q*Math.sin(tau),p*Math.cos(tau))*180/Math.PI;
      svg+='<g transform="translate('+x+' '+y+')"><circle r="32" class="dial"/><path d="M0 -32v5M0 32v-5M32 0h-5M-32 0h5" stroke="var(--muted)"/><g transform="rotate('+turn+')" fill="var(--'+color+')"><path d="M-2 0V-16H-6L0-26L6-16H2V0Z"/><circle r="4"/></g></g>';
    }
    $('scene').innerHTML=svg;
    $('scene').setAttribute('aria-label',(bridge?'Eight restoring rates':'A schematic of the doubled complete graph')+' and ten phases from '+names[a]+' to '+names[b]);
    $('pair').textContent=names[a]+' → '+names[b]+'   ·   τ = '+fmt(side*deg/2)+'°';
    $('energy').textContent='E = −15';
    $('start').textContent=names[a]; $('end').textContent=names[b];
    $('travel').setAttribute('aria-valuetext',fmt(side*deg/2)+' degrees');
    $('caption').innerHTML=bridge ? (t===0||t===1?'At the junction, three rates reach zero. These bars show the limits from the open arc.':'The eight bars share a scale from 0 to 6. Move toward either end to see the three slow rates fall together.') :
      'Choose two vertices in turn. The <b>four blue hands</b> agree in the two sign vectors. The <strong>six red hands</strong> disagree and turn the other way. Crossings in the drawing are not junctions.';
    afterDraw?.(bridge);
  }
  function choose(i) {
    if(!next){
      if(i===b)b=a;
      a=i;
      next=1;
    }else if(i!==a){b=i;next=0}
    $('figtitle').textContent=next?'Choose the second state':'The graph & the ten phases';
    draw();
  }
  const selectors=document.createElement('div');
  selectors.className='vertices';
  $('scene').after(selectors);
  points.forEach(([x,y],i)=>{
    const btn=document.createElement('button');
    btn.style.left=x/6+'%';btn.style.top=y/3.1+'%';
    btn.setAttribute('aria-label','Select vertex '+names[i]);
    btn.onclick=()=>choose(i);
    selectors.append(btn);
  });
  $('travel').oninput=draw;
  $('middle').onclick=()=>{$('travel').value=90;draw()};
  $('flip').onclick=()=>{side*=-1;draw()};
  $('reset').onclick=()=>{a=0;b=1;side=1;next=0;if(chapter==='graph')$('figtitle').textContent='The graph & the ten phases';$('travel').value=64;draw()};

  function show(key,claim,node,renderMath){
    chapter=profile.visuals[key]?.scene;
    if(!chapter)return;
    const bridge=chapter==='bridge',plate=profile.visuals[key].plate;
    $('number').textContent=node.number;
    $('page').href=pdf(node.page);$('page').textContent='Paper · p. '+node.page+' ↗';
    $('guideTitle').textContent=node.title;
    for(const id of Object.keys(steps))$('title-'+id).hidden=id!==chapter;
    selectors.hidden=bridge;
    $('figtitle').textContent=bridge?'Normal rates & phases':'The graph & the ten phases';
    $('plate').hidden=!plate;
    $('plate').href=doc+'visual_proof/'+profile.guidePDF+'#page='+(plate+1);
    $('plate').textContent='Visual guide · plate '+plate;
    $('seeLean').href=url('lean/'+key);
    $('seeLean').textContent=bridge?'Lean fragment ↓':'Lean proof ↓';
    $('text').replaceChildren();
    steps[chapter].forEach(([title,body,ref],i)=>{
      const block=element('details','');
      block.open=i===1;
      block.append(element('summary','0'+(i+1)+'   '+title),element('p',body));
      if(i===1)block.append(element('div',bridge?'\\[W^2=9I-\\sin^2(2τ)G\\]':'\\[z=s_a\\cos τ+i\\,s_b\\sin τ\\]'),
        element('p',bridge?'This squared identity is where the Lean fragment ends.':'Each clock has squared length cos² τ + sin² τ = 1. The combination stays in the +3 eigenspace, so it stays at the minimum.'));
      block.append(Object.hasOwn(nodes,ref)?jump('node/'+ref,nodes[ref].title+' ↓'):jump('lean/'+key+'/'+ref,'See this step in Lean ↓'));
      $('text').append(block);
    });
    renderMath($('text'));
    draw();
  }
  return {show,
    identify(fn){
      const identify=(el,scope,form)=>fn(el,form,scope);
      afterDraw=bridge=>{
        const labels=[...$('scene').querySelectorAll('text')];
        if(bridge){
          for(const label of labels.filter(n=>n.textContent.startsWith('λ')))
            identify(label,'sec:bridge','\\lambda^\\pm');
        }else{
          for(const label of labels)identify(label,'sec:intro','s_i');
        }
        identify($('energy'),'sec:geometry','E');
        const pair=$('pair'),[names,angle]=pair.textContent.split('τ');
        const tau=element('span','τ'+angle);
        identify(tau,'sec:bridge','\\tau');
        pair.replaceChildren(names,tau);
      };
    },
    stepTitle(name){return steps[chapter]?.find(step=>step[2]===name)?.[0]},
    reveal(name){
      const i=steps[chapter]?.findIndex(step=>step[2]===name);
      if(i>=0)$('text').children[i].open=true;
    },
    save:()=>({a,b,side,next,angle:$('travel').value}),
    restore(state){
      ({a,b,side,next}=state);
      $('travel').value=state.angle;
      if(chapter==='graph')$('figtitle').textContent=next?'Choose the second state':'The graph & the ten phases';
      draw();
    }
  };
}

// Former proof addresses, companion defaults and links to individual proof passages.
createGuide.aliases={graph:'thm:graph',bridge:'thm:bridge'};
createGuide.sections={'paper-start':'thm:graph','sec:intro':'thm:graph','sec:geometry':'thm:graph','sec:bridge':'thm:bridge'};
createGuide.proofLinks={
  'thm:graph':[[0,'Energy along the circle','phaseEnergy_quadratureCircle'],[1,'The rectangle argument','rectangleGroundState_onCircle']],
  'thm:bridge':[[0,'Squared coupling identity','switchedCoupling_cos_two_mul_sq']]
};
createGuide.macros={'\\R':'\\mathbb{R}','\\C':'\\mathbb{C}','\\Z':'\\mathbb{Z}','\\one':'\\mathbf{1}',
  '\\diag':'\\operatorname{diag}','\\tr':'\\operatorname{tr}','\\supp':'\\operatorname{supp}',
  '\\M':'\\mathcal{M}','\\Q':'\\mathcal{Q}','\\D':'\\mathcal{D}','\\E':'\\mathcal{E}',
  '\\dd':'\\,\\mathrm{d}','\\dvol':'\\,\\mathrm{d}\\mathrm{vol}'};
