(function (DATA) {
if (!DATA) { document.getElementById('selfcheck').textContent = 'The page\'s data, pareto-data.js, did not load.'; return; }
const COLORS = { ragu_pedersen: 'var(--c-pedersen)', akita_fp128: 'var(--c-fp128)', akita_fp64: 'var(--c-gold)', akita_pasta_q64: 'var(--c-q64)', akita_pasta_sis: 'var(--c-sis)', akita_pasta: 'var(--c-pasta)', whir_pasta_arc: 'var(--c-whir)', whir_gold_arc: 'var(--c-whirgold)', whir_pasta_gold_arc: 'var(--c-whirhybrid)', plonky3_gold_arc: 'var(--c-plonky3)', flock_arc: 'var(--c-flock)',
  whir_pasta_rec: 'var(--c-whirrec)', whir_gold_rec: 'var(--c-whirgoldrec)', whir_pasta_gold_rec: 'var(--c-whirhybridrec)', plonky3_gold_rec: 'var(--c-plonky3rec)', flock_rec: 'var(--c-flockrec)', bitz_arc: 'var(--c-bitz)', bitz_rec: 'var(--c-bitzrec)', kishu_fp64_conventional: 'var(--c-bitsq64)', kishu_fp64_poseidon: 'var(--c-bitsq64pos)', flock_akita_q128: 'var(--c-bitsakita)', hinoki_pasta: 'var(--c-hinoki)', tanuki: 'var(--c-tanuki)' };
const css = getComputedStyle(document.querySelector('#pareto .top'));  // the plot's theme, live; in the book the plot and controls keep the dark one
const color = f => css.getPropertyValue(COLORS[f].slice(4, -1)).trim();
let plotResizer = null;
const OFF_BY_DEFAULT = ['ragu_pedersen', 'whir_pasta_arc', 'whir_gold_arc', 'whir_pasta_gold_arc', 'plonky3_gold_arc', 'whir_pasta_rec', 'whir_gold_rec', 'whir_pasta_gold_rec', 'plonky3_gold_rec', 'tanuki'];
// The family list's sections, each under its heading: the pre-quantum scheme; the lattice-based
// schemes; the hash-based ones.
const GROUPS = [  // heading, the section it links to, families
  ['Pre-quantum (126 bits)', '#pedersen-ipa', ['ragu_pedersen']],
  ['Lattice-based', '#lattice-based-families', ['akita_fp128', 'akita_fp64', 'akita_pasta_q64', 'akita_pasta_sis', 'akita_pasta', 'kishu_fp64_conventional', 'kishu_fp64_poseidon', 'flock_akita_q128']],
  ['Hash-based', '#hash-based-families', ['bitz_arc', 'bitz_rec', 'flock_arc', 'flock_rec', 'whir_pasta_arc', 'whir_pasta_rec', 'whir_gold_arc', 'whir_gold_rec', 'whir_pasta_gold_arc', 'whir_pasta_gold_rec', 'plonky3_gold_arc', 'plonky3_gold_rec', 'hinoki_pasta', 'tanuki']],
];
const order = GROUPS.flatMap(([, , fams]) => fams);
const famBox = document.getElementById('families');
// Each family's swatch uses the marker shapes its points have in the plot: a
// circle for configurations needing parameter changes only, a square for the
// rest, both where a family has both.
GROUPS.forEach(([heading, href, group], i) => {
  const h = document.createElement('a');
  h.className = 'eyebrow';
  h.href = href;
  h.textContent = heading;
  h.style.display = 'block';
  if (i) h.style.marginTop = '6px';
  famBox.appendChild(h);
  for (const f of group) {
    const l = document.createElement('label');
    const shapes = [...new Set(DATA.points.filter(p => p.family === f).map(p => p.change === 'none' ? 'circle' : 'square'))].sort();
    const swatches = shapes.map(s => `<span class="swatch ${s}" style="background:${COLORS[f]}"></span>`).join('');
    // The WHIR-type families and Plonky3 start unticked: Akita beats them on every measure,
    // and their many configurations crowd the picture; the families list turns them on.
    // Tanuki starts unticked too, since its figures are stale.
    const on = OFF_BY_DEFAULT.includes(f) ? '' : 'checked';
    l.innerHTML = `<input type="checkbox" class="fam" value="${f}" id="fam-${f}" ${on}><span class="swatches">${swatches}</span><span>${DATA.labels[f]}</span>`;
    famBox.appendChild(l);
  }
});
// The transaction prover may be chosen as the second measure, the third, or both, each side with
// its own application list; the third's list is a copy of the second's.
const SIDES = ['second', 'third'];
const txSelect = side => document.getElementById(side === 'second' ? 'txapp2' : 'txapp3');
txSelect('third').innerHTML = txSelect('second').innerHTML;
const measureOf = side => document.querySelector(`input[name=${side}]:checked`).value;
// The point property that a side's measure reads: the transaction prover's value differs by
// side, since each side has its own application.
const measureKey = side => { const m = measureOf(side); return m === 'transaction' ? `transaction_${side}` : m; };
const txSides = () => SIDES.filter(side => measureOf(side) === 'transaction');
// With neither measure the transaction prover, the second's list stands for both: the third
// follows it, so that choosing the measure on either side afterwards starts from that choice.
txSelect('second').addEventListener('change', () => { if (txSides().length === 0) txSelect('third').value = txSelect('second').value; });
// The selected option's text in full, and shortened for an axis title.
const txName = side => txSelect(side).selectedOptions[0].textContent.trim();
function txShort(side) {
  const text = txName(side).replace(/\s*\(.*$/, '');
  return text.length > 44 ? text.slice(0, 42).trimEnd() + '…' : text;
}
// A Tachyon transaction as the application needs Tachyon's header of nine elements, and so
// does the recovery circuit, whose primary input is the anchor, rk, the nullifier and SigHash,
// alone or as a migration's input (the migrations' names start with their pool's).
let userHeader = 2, lastForced = false;  // the header chosen on the control, kept through a forced spell
function forcedHeader() {
  return txSides().some(side => { const app = txSelect(side).value; return app.startsWith('tachyon') || app.startsWith('recovery') || app.startsWith('ironwood') || app.startsWith('ijs') || app.startsWith('sprout') || app.startsWith('sapling') || app.startsWith('orchard'); });
}
// A step-rank box covers the step lengths from 2^rank up to, but not including, 2^(rank + 1):
// Kishu's configurations are at eight lengths to a doubling, so their step ranks are not whole.
function selected() {
  const fams = [...document.querySelectorAll('.fam:checked')].map(e => e.value);
  const stepRanks = [...document.querySelectorAll('.step-rank:checked')].map(e => +e.value);
  const packings = [...document.querySelectorAll('.packing:checked')].map(e => e.value);
  const paramsOnly = document.getElementById('paramsonly').checked;
  const zk = document.getElementById('zk').checked;
  // A configuration's level is its own kind's: the lattice security floor for a lattice-based
  // family, and the hash-based soundness level for a family whose only assumption is the random
  // oracle. The pre-quantum family, Pedersen-IPA, has neither and is shown whenever its box is
  // ticked, whatever the floor and the choice of hashes.
  const floor = +document.querySelector('input[name=floor]:checked').value;
  const hashLevel = +document.querySelector('input[name=hashlevel]:checked').value;
  const grind = document.getElementById('grind').value;
  const hashes = hashesChoice();
  const level3 = level3Policy(hashes);
  return DATA.points.filter(p => fams.includes(p.family) && (p.step_rank === null || stepRanks.includes(Math.floor(p.step_rank)))    && (p.packing === null || packings.includes(p.packing ? 'packed' : 'today')) && (!paramsOnly || p.change === 'none')
    && (p.zk === null || p.zk === zk) && (p.floor === null || !p.pq || p.floor === (hashBased(p.family) ? hashLevel : floor))
    && (!p.pq || p.hashes === 'any' || p.hashes === 'blake3' || p.hashes === level3 || (hashes === 'poseidon' && p.hashes === 'poseidon'))  // the option adds the Poseidon-priced configurations to the BLAKE3 ones; the 170-bit floor's configurations are under one of its policies alone
    && (p.grind === undefined || p.grind === null || String(p.grind) === grind));
}
const hashesChoice = () => document.querySelector('input[name=hashes]:checked').value;
// The 170-bit floor's policy that the choice of hashes selects. A hash that matches the floor is
// BLAKE2b-384, or SHA3-384 with its box ticked; conventional hashes only is BLAKE3 there too.
const level3Policy = hashes => hashes !== 'matching' ? 'level3_blake3' : document.getElementById('sha3_384').checked ? 'level3_sha3_384' : 'level3_blake2b';
const ASSUMPTION = { ragu_pedersen: 'discrete log on Pallas and Vesta', akita_fp128: 'Module-SIS, random oracle', akita_fp64: 'Module-SIS, random oracle', akita_pasta_q64: 'Module-SIS, random oracle', akita_pasta_sis: 'Module-SIS, random oracle', akita_pasta: 'Module-SIS, random oracle', kishu_fp64_conventional: 'Module-SIS, random oracle', kishu_fp64_poseidon: 'Module-SIS, random oracle', flock_akita_q128: 'Module-SIS, random oracle; security ledger open',
  hinoki_pasta: 'random oracle', tanuki: 'random oracle', whir_pasta_arc: 'random oracle', whir_gold_arc: 'random oracle', whir_pasta_gold_arc: 'random oracle', plonky3_gold_arc: 'random oracle', flock_arc: 'random oracle', bitz_arc: 'random oracle',
  whir_pasta_rec: 'random oracle', whir_gold_rec: 'random oracle', whir_pasta_gold_rec: 'random oracle', plonky3_gold_rec: 'random oracle', flock_rec: 'random oracle', bitz_rec: 'random oracle' };
const hashBased = family => ASSUMPTION[family] === 'random oracle';
const SYMBOL = { none: 'circle', code: 'square', design: 'square' };
const CHANGE = { none: 'parameters only', code: 'code changes', design: 'design changes' };
// Pareto dominance on seven axes: bytes, the chosen second and third measures, native support for
// the Pasta base field (more is better), the security assumption, how well the figures are
// founded, and the changes needed (all three, less is better). For each chosen measure that is a transaction prover there is one more
// requirement, which the page does not show as an axis: 1 for a configuration that proves that
// transaction in one step and 2 for any other, so that taking more steps never beats taking one. The assumption ranks a random oracle alone below Module-SIS with a random
// oracle, below the open security ledger; the changes rank parameters only below code below
// design. It is taken to the tolerance chosen on the control (the model's pareto has the rule's
// statement and what follows from it): q beats p when q is no more than a factor 1 + eps worse
// on every measure and no worse on the requirements. The configurations are taken in increasing
// order of the product of their measures, then by family and label, and one is kept unless a
// kept one beats it. Two alike on every measure and requirement both stay if their families
// differ; of one family the first stands for both. At a tolerance of zero this is exact dominance.
function frontierAmong(pts, second, third) {
  const eps = +document.querySelector('input[name=tolerance]:checked').value;
  const measures = p => [p.bytes, p[second], p[third]];
  const stepKeys = [second, third].filter(k => k.startsWith('transaction_')).map(k => 'steps_' + k.slice('transaction_'.length));
  const requirements = p => [-p.pasta, p.assumption, p.confidence, DATA.change_level[p.change], ...stepKeys.map(k => p[k] === 1 ? 1 : 2)];
  const configurations = pts.map((p, i) => {
    const m = measures(p);
    return { p, i, m, r: requirements(p), product: m.reduce((sum, v) => sum + (v > 0 ? Math.log(v) : -Infinity), 0) };
  });
  const beats = (q, p) => {
    if (!q.m.every((v, k) => v <= (1 + eps) * p.m[k]) || !q.r.every((v, k) => v <= p.r[k])) return false;
    const tie = q.m.every((v, k) => v === p.m[k]) && q.r.every((v, k) => v === p.r[k]);
    return !tie || q.p.family === p.p.family;
  };
  const text = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
  const compare = (a, b) => a.product - b.product || text(a.p.family, b.p.family) || text(a.p.label, b.p.label) || a.i - b.i;
  const kept = [];
  for (const configuration of [...configurations].sort(compare)) {
    if (!kept.some(q => beats(q, configuration))) kept.push(configuration);
  }
  const keep = new Set(kept.map(configuration => configuration.p));
  return pts.filter(p => keep.has(p));
}
const second = () => measureOf('second');
// The swap button exchanges the second and third measures, with their applications; render()
// then greys out the mirrored choice on each side again.
document.getElementById('swapmeasures').addEventListener('click', () => {
  const s = second(), t = third();
  for (const box of document.querySelectorAll('input[name=second]')) { box.disabled = false; box.checked = box.value === t; }
  for (const box of document.querySelectorAll('input[name=third]')) { box.disabled = false; box.checked = box.value === s; }
  const a2 = txSelect('second').value, a3 = txSelect('third').value;
  txSelect('second').value = a3;
  txSelect('third').value = a2;
  render();
});
// The 3D view opens from the low corner, bytes receding to the right and the second measure
// to the left, so that the best configurations are nearest the viewer; a constant uirevision
// keeps whatever the viewer turns it to.
const DEFAULT_CAMERA = { eye: { x: -1.25, y: -1.25, z: 1.0 }, up: { x: 0, y: 0, z: 1 } };
// The default eye fits the scene in a plot CAMERA_REF_WIDTH pixels wide. The vertical field of
// view is fixed, so a narrower plot crops the scene at the sides; the eye moves out in
// proportion, at the first render and when the plot's width changes.
const CAMERA_REF_WIDTH = 600;
const plotWidth = () => document.getElementById('plot').clientWidth || CAMERA_REF_WIDTH;
const cameraScale = w => Math.max(1, CAMERA_REF_WIDTH / w);
const scaledEye = (eye, k) => ({ x: eye.x * k, y: eye.y * k, z: eye.z * k });
// The eye's distance from the point it looks at, at the reference width. The orthographic
// projection ignores the distance and shows a unit of height either side of that point. The
// perspective projection, whose field of view is a quarter turn's half, shows the same there
// from 1 / tan(pi / 8). The eye is a little farther than that, by EYE_BACK, since perspective
// enlarges the near side of the scene and the whole then looks closer than it does under the
// orthographic projection. So the two projections draw the scene at about one size, and the
// zoom, which scales the scene, means the same under both. Nothing else moves the eye nearer
// or farther, so every render puts it at this distance.
const EYE_BACK = 1.05;
const EYE_DISTANCE = EYE_BACK / Math.tan(Math.PI / 8);
function eyeAtDistance(camera, k, upright) {
  const c = camera.center || { x: 0, y: 0, z: 0 };
  const d = { x: camera.eye.x - c.x, y: camera.eye.y - c.y, z: camera.eye.z - c.z };
  const f = EYE_DISTANCE * k / Math.hypot(d.x, d.y, d.z);
  return { ...camera, eye: { x: c.x + d.x * f, y: c.y + d.y * f, z: c.z + d.z * f }, ...(upright ? { up: { x: 0, y: 0, z: 1 } } : {}) };
}
// Every render asks for the drag by name: the orbit if the reader chose it from the mode bar,
// and otherwise the turntable, with the view drawn upright. Left to its
// default, Plotly picks the drag from the camera it is given: the turntable where the camera's
// up is within about 2.6 degrees of the vertical axis, and otherwise the orbit, in which a
// drag turns the view freely about any axis. And under the turntable it turns a camera that
// is not upright back to upright over half a second, at every render, without correcting a
// tilt below that threshold in the layout. So a view rolled by the wheel got the orbit at the
// next render, or, rolled only a little, swayed at each one. Under the turntable a roll
// lasts until the next render; under the orbit it is kept, and the wheel's rotation has no
// notch, since upright is no special place there.
let plotWidthRendered = 0;
// Toggling the projection carries the live camera and the zoom into the next render, so that
// only the projection changes and not the view.
let carryCamera = false;
document.getElementById('ortho').addEventListener('change', () => { carryCamera = true; });
// The 3D view's wheel handling, under either projection. Under the orthographic projection
// Plotly zooms by a fixed step, a tenth, for every wheel event, whatever the event's size, and
// a trackpad sends many events for one gesture. So the zoom is far too quick there, and
// coarse. This takes the wheel events before Plotly's own listener, on the canvas below, sees
// them, and rescales the scene itself, by a step in proportion to the event's size:
// exp(-WHEEL_RATE) a pixel scrolled. Under the perspective projection, scaling the scene
// about its centre gives the same picture as moving the camera toward it, so the one zoom
// serves both, and its state is the same whichever is shown. A fast swipe sends
// large events, and they count in full up to WHEEL_CAP pixels, so that the zoom
// accelerates with the swipe. A mouse wheel that reports lines, as Firefox's does, has a line
// counted as the pixels that make its three-line notch Plotly's step of a tenth. Then it saves the
// zoom into the layout and reports it, as Plotly does after its own step. An event that is
// more horizontal than vertical rotates the view about the axis through the screen, by the
// camera's own formula. A gesture is one or the
// other: its first WHEEL_LOCK pixels decide which, by the larger of the two directions,
// and it stays that until the wheel has been still for WHEEL_PAUSE milliseconds.
const WHEEL_RATE = 0.006;
const WHEEL_CAP = 50;
const WHEEL_LINE = Math.log(1.1) / 3 / WHEEL_RATE;
const WHEEL_LOCK = 4;
const WHEEL_PAUSE = 200;
// The scene is first drawn at FIRST_SCALE of the size at which its cube fills the plot's
// height, which leaves room for the axes' text. The zoom stays between these scales of the
// scene, where 1 is the scale it is first drawn at.
const FIRST_SCALE = 0.85;
const ZOOM_OUT_LIMIT = 0.75;
const ZOOM_IN_LIMIT = 6;
// The rotation has a notch where the scene's vertical axis is upright on the screen. A rotation
// that reaches upright stops there, and leaves only after ROLL_NOTCH more pixels of scroll.
const ROLL_NOTCH = 30;
const ROLL_HELD = 0.002;
let wheelGesture = { kind: null, last: 0, x: 0, y: 0, notch: 0 };
// The view's roll in radians: the angle on the screen between the camera's up and the scene's
// vertical axis, zero when upright; null where the view looks straight along that axis.
function viewRoll(c) {
  const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const unit = a => { const n = Math.hypot(...a); return n < 1e-9 ? null : a.map(v => v / n); };
  const flat = (a, v) => unit(sub(a, v.map(k => k * dot(a, v))));
  const v = unit(sub([c.eye.x, c.eye.y, c.eye.z], [c.center.x, c.center.y, c.center.z]));
  if (!v) return null;
  const upright = flat([0, 0, 1], v), up = flat([c.up.x, c.up.y, c.up.z], v);
  if (!upright || !up) return null;
  return Math.atan2(dot(v, cross(upright, up)), dot(upright, up));
}
function listenForWheel(gd) {
  gd.addEventListener('wheel', ev => {
    if (document.querySelector('input[name=view]:checked').value !== '3d') return;
    const scene = gd._fullLayout.scene && gd._fullLayout.scene._scene;
    if (!scene || !scene.glplot) return;
    ev.stopImmediatePropagation();
    ev.preventDefault();
    const lines = ev.deltaMode === 1 ? WHEEL_LINE : 1;
    let dx = ev.deltaX * lines, dy = ev.deltaY * lines;
    const now = performance.now();
    if (now - wheelGesture.last > WHEEL_PAUSE) wheelGesture = { kind: null, last: now, x: 0, y: 0, notch: 0 };
    wheelGesture.last = now;
    if (wheelGesture.kind === null) {
      // Not yet decided: gather the gesture's first pixels, and apply them once it is.
      dx = wheelGesture.x += dx;
      dy = wheelGesture.y += dy;
      if (Math.max(Math.abs(dx), Math.abs(dy)) < WHEEL_LOCK) return;
      wheelGesture.kind = Math.abs(dx) > Math.abs(dy) ? 'rotate' : 'zoom';
    }
    const update = {};
    if (wheelGesture.kind === 'rotate') {
      const camera = scene.camera;
      const roll = gd._fullLayout.scene.dragmode === 'orbit' ? null : viewRoll(scene.getCamera());
      if (roll !== null && Math.abs(roll) < ROLL_HELD) {
        // In the notch: scroll is gathered, and nothing turns until there is enough of it.
        wheelGesture.notch += dx;
        if (Math.abs(wheelGesture.notch) < ROLL_NOTCH) return;
        wheelGesture.notch = 0;
      }
      camera.view.rotate(now, 0, 0, -dx * (camera.flipX ? 1 : -1) * Math.PI * camera.rotateSpeed / window.innerWidth);
      const after = viewRoll(scene.getCamera());
      if (roll !== null && after !== null && Math.abs(roll) >= ROLL_HELD && Math.abs(roll) < Math.PI / 2 && roll * after <= 0) {
        // The turn passed upright: stop exactly there.
        const c = scene.getCamera();
        camera.lookAt([c.eye.x, c.eye.y, c.eye.z], [c.center.x, c.center.y, c.center.z], [0, 0, 1]);
        wheelGesture.notch = 0;
      }
      update['scene.camera'] = scene.getCamera();
    } else {
      const a = scene.glplot.getAspectratio();
      const scale = Math.max(a.x, a.y, a.z) / FIRST_SCALE;
      const wanted = Math.exp(-WHEEL_RATE * Math.max(-WHEEL_CAP, Math.min(WHEEL_CAP, dy)));
      // A step that would cross a limit is shortened to land on it; one already past it does nothing.
      const step = wanted < 1
        ? Math.max(wanted, Math.min(1, ZOOM_OUT_LIMIT / scale))
        : Math.min(wanted, Math.max(1, ZOOM_IN_LIMIT / scale));
      scene.glplot.setAspectratio({ x: step * a.x, y: step * a.y, z: step * a.z });
      update['scene.aspectratio'] = scene.glplot.getAspectratio();
      if (gd.layout.scene.aspectmode !== 'manual') {
        scene.fullSceneLayout.aspectmode = gd.layout.scene.aspectmode = update['scene.aspectmode'] = 'manual';
      }
    }
    requestAxisText(gd);
    scene.saveLayout(gd.layout);
    gd.emit('plotly_relayout', update);
  }, { capture: true, passive: false });
}
const third = () => measureOf('third');
// The measures in work units, which the unit option converts.
const WORK_MEASURES = ['prover', 'accumulation_prover', 'verify', 'transaction_second', 'transaction_third'];
// Prover and decider work are stored in 64-bit word multiplications; the
// unit option shows them as milliseconds at 3e9 per second on one core, to three
// significant figures, or to the nearest millisecond from a second up.
const unit = () => document.querySelector('input[name=unit]:checked').value;
const unitFactor = () => unit() === 'ms' ? 1 / 3e6 : 1;
const unitName = () => unit() === 'ms' ? 'ms' : '64‑bit muls';
const fmtMs = v => v >= 1000 ? fmt(Math.round(v)) : v.toPrecision(3);  // keeps a trailing zero: 8.90
const fmtWork = v => unit() === 'ms' ? fmtMs(v) : fmt(Math.round(v));
const val = (p, key) => WORK_MEASURES.includes(key) ? p[key] * unitFactor() : p[key];
// An axis title, broken into lines of at most `width` characters at its spaces. A title in the
// 3D view runs along an axis that may be short on the screen and near its edge, so the
// accumulation prover's gloss is left to the measure's control there (`short`).
const wrapTitle = (text, width) => text.split('<br>').map(part => {
  const lines = [''];
  for (const word of part.split(' ')) {
    const last = lines.length - 1;
    if (lines[last] && lines[last].length + 1 + word.length > width) lines.push(word);
    else lines[last] += (lines[last] ? ' ' : '') + word;
  }
  return lines.join('<br>');
}).join('<br>');
const TITLE_WIDTH = 48;
// The text of the 3D view's axes.
//
// Plotly places an axis's text in the scene, not on the screen: it moves the text off the
// axis's middle along one or both of the other two axes, by a distance belonging to each,
// converted to the scene's units at the depth of the scene's middle. So the gap seen shrinks
// where such an axis points toward the viewer, grows where both are used, and may run along
// the axis and not away from it; and the three distances are shared between the three axes'
// texts. A title placed that way lands on the tick labels at many angles, and no choice of
// distances prevents it.
//
// So the page draws the titles itself, as elements laid over the plot (placeAxisTitles), and
// gives Plotly empty ones. A title sits at the middle of its axis as the screen shows it,
// TITLE_GAP pixels beyond where the tick labels are, at right angles to the axis and away from
// the scene's middle, and runs as a line along the axis would there, the right way up. Plotly's own image export
// does not include them.
//
// The tick labels stay Plotly's. axisEdges projects each axis, and each move that Plotly
// makes, with the scene's own matrices, and finds a factor for each of the three distances,
// within GAP_FACTOR_LIMITS, such that no axis's tick labels are farther out than TICK_PAD.
// The move projected is the whole one, since under the perspective projection a move toward
// the viewer grows faster on the screen than its length. The factors in use follow the ones
// found by GAP_EASE of the difference at each frame until they meet.
//
// Plotly draws the axes' text at one size on the screen whatever the zoom, so that it is
// cramped against a scene zoomed out and small beside one zoomed in. Text that kept its size
// relative to the scene would be too small to read zoomed out. So the titles, the tick labels,
// and their distances from the axis grow with the scene's scale to the power
// TEXT_ZOOM_EXPONENT, between the two. The tick labels' sizes are rounded to half a pixel, so
// that a zoom does not rebuild them at every wheel event.
//
// The text is restyled after each render, which resets the sizes to the layout's, and after
// each step of a zoom or a rotation, by the wheel or by a drag (requestAxisText). The work is
// done once a frame however many steps the frame saw, at the frame's end, after Plotly has
// drawn the scene with the edges and the scale that the placement reads; then on one frame
// more, and on further frames while the factors ease, up to GAP_EASE_FRAMES.
const TITLE_GAP = 35, TICK_PAD = 18, TEXT_ZOOM_EXPONENT = 0.5, TITLE_FLIP = 0.35;
const GAP_FACTOR_LIMITS = [0.3, 2.5], GAP_EASE = 0.3, GAP_EASE_FRAMES = 30;
let sceneTitles = ['', '', ''];  // the 3D axes' titles, set at each render
function axisEdges(scene, distance) {
  const glplot = scene.glplot, axes = glplot.axes, props = axes.lastCubeProps;
  scene.getCamera();  // brings the view matrix up to the camera's latest step
  const { model, view, projection } = glplot.cameraParams, canvas = glplot.canvas;
  if (!props || !view || !canvas || !canvas.clientHeight) return null;
  // Column-major 4 x 4 matrices, as WebGL has them. A point's place on the screen is in
  // pixels from the canvas's middle, rightward and upward.
  const apply = (m, v) => [0, 1, 2, 3].map(r => m[r] * v[0] + m[4 + r] * v[1] + m[8 + r] * v[2] + m[12 + r] * v[3]);
  const screen = point => {
    const v = apply(projection, apply(view, apply(model, [...point, 1])));
    return [v[0] / v[3] * canvas.clientWidth / 2, v[1] / v[3] * canvas.clientHeight / 2];
  };
  // Plotly's conversion of a distance to the scene's units (gl-axes3d's pixelScaleF).
  const depth = projection[3] * view[12] + projection[7] * view[13] + projection[11] * view[14] + projection[15] * view[15];
  const unit = (scene.camera._ortho ? 2 : 1) * glplot.pixelRatio * depth / canvas.height;
  const swapped = (i, j) => !!(props.cubeEdges[i] & (1 << j));
  // For each axis: its middle, on the edge that Plotly draws it on; that middle and the
  // axis's run as the screen shows them; and the other axes that its text moves along.
  const edges = [0, 1, 2].map(i => {
    const middle = [0, 1, 2].map(j => j === i ? (axes.bounds[0][j] + axes.bounds[1][j]) / 2 : axes.bounds[swapped(i, j) ? 1 : 0][j]);
    const ends = [0, 1].map(e => screen(middle.map((v, j) => j === i ? axes.bounds[e][j] : v)));
    return { middle, from: screen(middle), run: [ends[1][0] - ends[0][0], ends[1][1] - ends[0][1]],
      along: [0, 1, 2].filter(j => j !== i && ((props.axis[j] > 0) !== swapped(i, j))) };
  });
  // How far an axis's text is seen to move under the factors q, in pixels: in all, or
  // (`clear`) only at right angles to the axis as it is seen.
  const gap = (i, q, clear) => {
    const { middle, from, run, along } = edges[i];
    const to = screen(middle.map((v, j) => along.includes(j) ? v + (swapped(i, j) ? 1 : -1) * q[j] * distance * unit / model[5 * j] : v));
    const d = [to[0] - from[0], to[1] - from[1]], length = Math.hypot(...run);
    return !clear || length < 1 ? Math.hypot(...d) : Math.abs(d[0] * run[1] - d[1] * run[0]) / length;
  };
  const clamp = v => Math.max(GAP_FACTOR_LIMITS[0], Math.min(GAP_FACTOR_LIMITS[1], v));
  let q = [1, 1, 1];
  for (let round = 0; round < 16; round++) {
    q = q.map((v, j) => {
      const users = [0, 1, 2].filter(i => edges[i].along.includes(j));
      if (!users.length) return v;
      return clamp(v * Math.sqrt(distance / (Math.max(...users.map(i => gap(i, q))) || 1e-9)));
    });
  }
  const centre = screen([0, 1, 2].map(j => (axes.bounds[0][j] + axes.bounds[1][j]) / 2));
  // Where lines along each axis meet on the screen under the perspective projection: the
  // axis's direction as a point at infinity, projected. None under the orthographic one.
  const vanish = [0, 1, 2].map(i => {
    const v = apply(projection, apply(view, apply(model, [0, 1, 2, 3].map(j => j === i ? 1 : 0))));
    return Math.abs(v[3]) < 1e-6 ? null : [v[0] / v[3] * canvas.clientWidth / 2, v[1] / v[3] * canvas.clientHeight / 2];
  });
  return { factors: q, centre, edges: edges.map((e, i) => ({ from: e.from, run: e.run, vanish: vanish[i], clear: gap(i, q, true) })) };
}
function placeAxisTitles(gd, scene, f, found) {
  let layer = gd.querySelector(':scope > .axis-titles');
  if (!scene || !found) { if (layer) layer.style.display = 'none'; return; }
  if (!layer) {
    layer = document.createElement('div');
    layer.className = 'axis-titles';
    Object.assign(layer.style, { position: 'absolute', inset: '0', pointerEvents: 'none', overflow: 'hidden' });
    if (getComputedStyle(gd).position === 'static') gd.style.position = 'relative';
    gd.appendChild(layer);
  }
  layer.style.display = '';
  const fl = gd._fullLayout.scene, canvas = scene.glplot.canvas;
  const box = canvas.getBoundingClientRect(), base = layer.getBoundingClientRect();
  const place = p => [box.left - base.left + box.width / 2 + p[0], box.top - base.top + box.height / 2 - p[1]];
  const centre = place(found.centre);
  ['xaxis', 'yaxis', 'zaxis'].forEach((k, i) => {
    const el = layer.children[i] || layer.appendChild(document.createElement('div'));
    if (el.dataset.text !== sceneTitles[i]) {
      el.dataset.text = sceneTitles[i];
      el.replaceChildren(...sceneTitles[i].split('<br>').flatMap((line, n) => n ? [document.createElement('br'), line] : [line]));
    }
    const font = fl[k].title.font;
    Object.assign(el.style, { position: 'absolute', left: '0', top: '0', willChange: 'transform', whiteSpace: 'nowrap', textAlign: 'center', lineHeight: '1.25',
      fontFamily: font.family, fontSize: `${font.size * f}px`, color: font.color });
    const { from, run, vanish, clear } = found.edges[i], at = place(from);
    const along = [run[0], -run[1]], length = Math.hypot(...along);
    let out = length >= 8 ? [-along[1] / length, along[0] / length] : [at[0] - centre[0], at[1] - centre[1]].map((v, _, a) => v / (Math.hypot(...a) || 1));
    if (out[0] * (at[0] - centre[0]) + out[1] * (at[1] - centre[1]) < 0) out = [-out[0], -out[1]];
    // The title's height is measured only when its text or size changes, since asking for it
    // makes the browser lay the page out.
    const sized = `${sceneTitles[i]}|${el.style.fontSize}|${el.style.fontFamily}`;
    if (el._sized !== sized) { el._sized = sized; el._height = el.offsetHeight; }
    const distance = clear * TICK_PAD / (TICK_PAD + TITLE_GAP) + TITLE_GAP * f + el._height / 2;
    const centred = [at[0] + out[0] * distance, at[1] + out[1] * distance];
    // The title runs as a line in the scene along the axis would at the title's place: toward
    // the point where such lines meet, which is not the axis's own angle on the screen. An
    // axis seen nearly end on has no direction to speak of, and the title keeps the angle it had.
    const meet = vanish && place(vanish);
    const lie = meet ? [meet[0] - centred[0], meet[1] - centred[1]] : along;
    // A line has two readings, half a turn apart. A title keeps the one nearer the angle it
    // had until that is well past upright, so that it does not flip back and forth about
    // upright; one that starts near upright reads upward.
    if (length >= 8 && Math.hypot(...lie) >= 8) {
      let angle = Math.atan(lie[1] / (lie[0] || 1e-9));
      if (el._angle === undefined) { if (angle > Math.PI / 2 - TITLE_FLIP) angle -= Math.PI; }
      else {
        angle += Math.PI * Math.round((el._angle - angle) / Math.PI);
        if (Math.abs(angle) > Math.PI / 2 + TITLE_FLIP) angle -= Math.sign(angle) * Math.PI;
      }
      el._angle = angle;
    }
    const angle = el._angle || 0;
    el.style.transform = `translate(${centred[0]}px, ${centred[1]}px) translate(-50%, -50%) rotate(${angle}rad)`;
  });
}
function styleAxisText(gd) {
  const fl = gd._fullLayout.scene, scene = fl && fl._scene;
  if (!scene || !scene.glplot || !scene.axesOptions) { placeAxisTitles(gd, null); return false; }
  const a = scene.glplot.getAspectratio();
  const f = (Math.max(a.x, a.y, a.z) / FIRST_SCALE) ** TEXT_ZOOM_EXPONENT;
  const half = v => Math.round(2 * v * f) / 2;
  const opts = scene.axesOptions;
  const found = axisEdges(scene, (TICK_PAD + TITLE_GAP) * f);
  placeAxisTitles(gd, scene, f, found);
  if (!found) return false;
  const before = scene._gapFactors || found.factors;
  const q = scene._gapFactors = found.factors.map((v, j) => Math.abs(v - before[j]) < 0.02 ? v : before[j] + GAP_EASE * (v - before[j]));
  const easing = q.some((v, j) => v !== found.factors[j]);
  const wanted = {
    tickSize: ['xaxis', 'yaxis', 'zaxis'].map(k => half(fl[k].tickfont.size)),
    tickPad: q.map(v => half(TICK_PAD * v)),
  };
  if (Object.keys(wanted).every(k => wanted[k].every((v, i) => opts[k][i] === v))) return easing;
  Object.assign(opts, wanted);
  scene.glplot.axes.update(opts);
  scene.glplot.redraw();
  return easing;
}
let axisText = { frames: 0, run: 0, queued: false };
function requestAxisText(gd, frames = 2, fresh = true) {
  axisText.frames = Math.max(axisText.frames, frames);
  if (fresh) axisText.run = 0;
  if (axisText.queued) return;
  axisText.queued = true;
  requestAnimationFrame(() => {
    axisText.queued = false;
    const easing = styleAxisText(gd);
    axisText.frames--;
    axisText.run++;
    if (axisText.frames > 0 || (easing && axisText.run < GAP_EASE_FRAMES)) requestAxisText(gd, Math.max(axisText.frames, 1), false);
  });
}
const measureTitle = (m, short = false) => wrapTitle(m.startsWith('transaction_') ? `transaction prover ${unitName()}<br>${txShort(m.slice('transaction_'.length))}` : ({ prover: `prover commitment work, ${unitName()} per step`, accumulation_prover: short ? `accumulation prover ${unitName()} per step` : `accumulation prover ${unitName()} per step: the merge's commitments and the fold's sum-checks`, gates: 'merge gates', accumulation: 'accumulation atoms per merge', verify: `decider ${unitName()}`, memory: 'accumulator bytes', peak_memory: 'peak fuse memory, bytes' })[m], TITLE_WIDTH);
function fmt(n) { return n.toLocaleString('en-GB'); }
// The transaction measure's steps: the application's units in the configuration's arithmetization,
// hashed under the configuration's own policy, or under the selected one for a configuration priced
// under either, in as many steps as the configuration's step holds, rounded up. A Tachyon
// transaction is a list of proof-tree nodes, re-packed for the step size at each step rank: a node
// larger than a step takes whole steps and its remainder joins the rest, which fill steps first-fit
// decreasing; a Tachyon tree's last nodes, Ragu's two rerandomization fuses, are steps of their
// own. The model's tx_steps is the same function.
// An application's own hashing is counted under the page's policy for a configuration with no
// hashing of its own. At the 170-bit floor it is counted under the configuration's own policy
// where that policy's hash matches the floor, and at BLAKE3's count under the BLAKE3 policy.
const appPolicy = (p, policy) => p.hashes === 'any' ? policy : p.hashes === 'level3_blake3' ? 'blake3' : p.hashes;
// The sizings of the application that the configuration chooses among, each [units, Kishu's
// application PIOP work]. A fixed-base multiplication's windows trade digits against cost, and
// which trade is best depends on the step around the circuit. So a Kishu configuration has several
// sizings of an application with such multiplications (DATA.alternatives), in decreasing order of
// digits. It takes the one of least transaction work. Every other configuration has the one. The
// model's app_sizings is the same function.
const appSizings = (p, kind, policy) => {
  const hp = appPolicy(p, policy);
  const several = (DATA.alternatives[kind] || {})[p.arith];
  return several ? several[hp] : [[DATA.applications[kind][p.arith][hp], ((DATA.piop[kind] || {})[p.arith] || {})[hp] || 0]];
};
// A proof tree's nodes packed into steps of capacity cap: a node larger than a step takes
// whole steps and its remainder joins the rest, which fill steps first-fit decreasing; the
// tree's last `own` nodes, a Tachyon tree's rerandomization fuses, are steps of their own.
// One of the packed steps is the tree's first, a leaf, which holds no merge and so has
// leafExtra more room: where that takes the emptiest step's content as well, there is a step
// fewer. The step after it holds a merge with no fold and so has secondExtra more room, and
// takes the next emptiest step's content likewise. Returns [steps, packed steps].
function packNodes(nodes, cap, own, leafExtra, secondExtra) {
  let whole = 0;
  const items = [];
  for (const node of own ? nodes.slice(0, -own) : nodes) {
    whole += Math.floor(node / cap);
    if (node % cap) items.push(node % cap);
  }
  items.sort((a, b) => b - a);
  const bins = [];
  for (const item of items) {
    const bin = bins.findIndex(b => b + item <= cap);
    if (bin < 0) bins.push(item); else bins[bin] += item;
  }
  let packed = whole + bins.length;
  let spare = [...bins].sort((a, b) => a - b);
  if (packed >= 2 && spare.length && spare[0] <= leafExtra) { packed -= 1; spare = spare.slice(1); }
  if (packed >= 3 && spare.length && spare[0] <= secondExtra) packed -= 1;
  return [own + packed, packed];
}
// A step's capacity for the application: a Kishu configuration's is what its merge leaves of the
// step, less the fingerprint route's digits on an application with multiplications (null where
// those leave no room, so the configuration cannot run that application at its step rank).
const stepCapacity = (p, kind) => (DATA.has_mults[kind] && 'step_units_mults' in p) ? p.step_units_mults : p.step_units;
// The room a step with no merge has beyond a step with one: the merge's digits for a Kishu
// configuration, and none otherwise or for an application whose leaf is made elsewhere.
const leafExtra = (p, kind) => (p.leaf_units == null || DATA.leaf_handoff.includes(kind)) ? 0 : p.leaf_units - p.step_units;
// The room that the step after a transaction's first has beyond a later step: the digits of the
// fold that its merge lacks; none for an application whose first merge has a fold or takes in a
// leaf made elsewhere.
const secondExtra = (p, kind) => (DATA.leaf_handoff.includes(kind) || DATA.wallet_handoff.includes(kind)) ? 0 : (p.second_extra || 0);
// [steps, packed steps] of a sizing's units: the steps in all, and those of them that hold the
// application's units.
function packingOf(p, kind, units, count, nopcd) {
  // One proof with no merge above it: the whole step is the application's (nopcd_units).
  if (nopcd && p.nopcd_units !== undefined) {
    const room = DATA.has_mults[kind] ? p.nopcd_units_mults : p.nopcd_units;
    const total = Array.isArray(units) ? units.reduce((a, b) => a + b, 0) : units * count;
    return total <= room ? [1, 1] : null;
  }
  const cap = stepCapacity(p, kind);
  if (cap == null) return null;
  const extra = leafExtra(p, kind), extra2 = secondExtra(p, kind);
  if (!Array.isArray(units)) {
    const total = units * count;
    const packed = total <= cap + extra ? 1 : Math.max(2, Math.ceil((total - extra - extra2) / cap));
    // A transaction that takes in a wallet's leaf has a step more, for the merge that takes it in.
    return [packed + (DATA.wallet_handoff.includes(kind) ? 1 : 0), packed];
  }
  return packNodes(units, cap, DATA.own_last_steps[kind] || 0, extra, extra2);
}
// A configuration with a cost per unit (Kishu, whose steps the merge and the application share)
// pays the application's units at that cost and its steps' merges at the accumulation prover; the
// other configurations pay as many steps at the per-step cost. Then the fingerprint route's
// per-step work on an application with multiplications, the masking fold (the user chain's
// accumulator, or the leaf alone for an application whose user hands over a bare leaf without
// a fuse, DATA.leaf_handoff), and Kishu's application PIOP.
// A Kishu transaction's first step has no children and holds no merge, unless its leaf is made
// elsewhere. The steps are a chain, so the first merge takes in a first step and has no fold
// (accumulation_first); a wallet handoff's merge takes in two steps and folds them. Any other merge's sum-checks run over the accumulator's digits in use: the merge's own,
// and the application's, all of the transaction's where one step holds it and a full step's
// room otherwise.
// Whether the checkbox for no proof-carrying data is in force, for the names below.
let NO_PCD = false;
const famName = f => NO_PCD && f === 'bitz_rec' ? 'BitZ over ℤ without ARC' : DATA.labels[f];
const labelOf = p => NO_PCD && p.nopcd_label ? p.nopcd_label : p.label;
function workOf(p, kind, units, piop, count, nopcd) {
  const packing = packingOf(p, kind, units, count, nopcd);
  if (packing == null) return null;
  const [steps, packed] = packing;
  // With no proof-carrying data the transaction is one proof: none unless one step holds it,
  // and none for an application whose leaf is handed over or taken in. It pays no merge. A
  // configuration that prices a step alone (nopcd_step, BitZ and the binary-field family) pays
  // that, whose prover's time includes the opening, and its own masks. The others are priced as
  // with proof-carrying data.
  if (nopcd && (steps !== 1 || DATA.leaf_handoff.includes(kind) || DATA.wallet_handoff.includes(kind))) return null;
  const alone = nopcd && p.nopcd_step !== undefined;
  if (alone && p.nopcd_step === null) return null;
  const total = Array.isArray(units) ? units.reduce((a, b) => a + b, 0) : units * count;
  const merges = DATA.leaf_handoff.includes(kind) ? steps : steps - 1;
  const inUse = packed === 1 ? total : stepCapacity(p, kind);
  const unfolded = merges && !DATA.wallet_handoff.includes(kind) ? 1 : 0;
  const base = p.unit_cost != null ? total * p.unit_cost + unfolded * p.accumulation_first + (merges - unfolded) * (p.accumulation_own + p.sumcheck_rate * inUse) : alone ? p.nopcd_step : steps * (p.step_prover + p.accumulation_prover);
  // A configuration with a measured opening (Kishu and Akita's two fields) pays it once, for the
  // opening that makes the transaction's proof succinct; it has no transaction where that
  // opening is outside the measured shapes (null). A leaf that is handed over is not opened by
  // the party that makes it.
  const opens = p.opening !== undefined && !DATA.leaf_handoff.includes(kind);
  if (opens && p.opening === null) return null;
  const opening = opens ? p.opening : 0;
  const work = base + opening + (DATA.has_mults[kind] ? (nopcd && p.nopcd_route_step !== undefined ? p.nopcd_route_step : (DATA.wallet_handoff.includes(kind) ? packed : steps) * (p.route_step || 0)) : 0) + (alone ? p.nopcd_fold : DATA.wallet_handoff.includes(kind) ? p.fold + p.fold_leaf : DATA.leaf_handoff.includes(kind) ? p.fold_leaf : p.fold) + piop * count;
  return { work, steps };
}
// The configuration's transaction at the sizing of least work, the first of equals, as {work,
// steps}; null where the configuration's step has no room left for the application's units at any
// sizing. The model's tx_choice is the same function.
function txChoice(p, kind, count, policy, nopcd) {
  // A configuration with measured transactions has one for the applications that it has a circuit
  // for, in one step, and none for any other.
  if (p.measured) {
    const work = count === 1 ? p.measured[kind] : undefined;
    return work === undefined ? null : { work, steps: 1 };
  }
  let best = null;
  for (const [units, piop] of appSizings(p, kind, policy)) {
    const found = workOf(p, kind, units, piop, count, nopcd);
    if (found != null && (best == null || found.work < best.work)) best = found;
  }
  return best;
}
const txStepsFor = (p, kind, count, policy, nopcd) => { const c = txChoice(p, kind, count, policy, nopcd); return c == null ? null : c.steps; };
const txWork = (p, kind, count, policy, nopcd) => { const c = txChoice(p, kind, count, policy, nopcd); return c == null ? null : c.work; };
// The text quotes transaction figures that the model computes with its own copy of this
// measure; the two copies are checked against each other here, on the configurations the text
// quotes.
{
  const bad = DATA.tx_checks.filter(c => {
    const p = DATA.points.find(q => q.family === c.family && q.label === c.label);
    return !p || Math.abs(txWork(p, c.app, c.count, c.policy, c.nopcd) - c.transaction) > 0.5;
  });
  if (bad.length) document.getElementById('selfcheck').textContent = `The transaction figures in the text were computed by the model and do not match this page's measure for: ${bad.map(c => `${c.family}, ${c.label}, ${c.app}`).join('; ')}.`;
}
// A padded axis range over the points' values of one key, in log10 units for a
// log axis, as Plotly expects.
function padded(basis, key, logAxis) {
  const v = basis.map(p => val(p, key));
  if (!v.length) return undefined;
  let lo = Math.min(...v), hi = Math.max(...v);
  if (logAxis) { lo = Math.log10(lo); hi = Math.log10(hi); }
  const pad = Math.max(0.05 * (hi - lo), logAxis ? 0.15 : 0.05 * Math.abs(hi) || 1);
  return [lo - pad, hi + pad];
}
// The held view: the scale and view it was captured in, and the axis ranges.
let held = null;
// A click on a point pins its hover text: the text stays, tied to the point, while the pointer
// moves and the plot is turned or zoomed. A click on the same point unpins it, and a click on
// another moves the pin. The pin is a Plotly annotation, which follows its point.
let pinned = null;         // the pinned configuration, one of DATA.points
let plotted = [];          // each family's plotted configurations, by trace number
let pinAnnotation = null;  // a configuration's annotation under the options last rendered
let pinKey = null;         // where the layout keeps annotations in the view last rendered
let pinListening = false;
// Which way the pin's box lies from its point, chosen when the point is pinned.
let pinSide = { right: true, up: true };
// The box's colours as Plotly's own hover box has them: the family's colour, a little
// transparent, with the text light or dark to contrast. The threshold is Plotly's, a brightness
// of 128, so that a family's pinned text has the ink of its hover text.
function pinColours(c) {
  const m = /^#([0-9a-f]{2})([0-9a-f]{2})([0-9a-f]{2})$/i.exec(c);
  if (!m) return { bg: c, ink: '#444' };
  const [r, g, b] = m.slice(1).map(h => parseInt(h, 16));
  return { bg: `rgba(${r},${g},${b},0.9)`, ink: 0.299 * r + 0.587 * g + 0.114 * b >= 128 ? '#444' : '#fff' };
}
// Pins a configuration, or with no configuration removes the pin. While a pin is up the plot shows
// no hover text (the stylesheet hides it), so the pinned text is the only one on the plot.
function setPin(configuration, at) {
  pinned = configuration || null;
  if (pinned && at) {
    const r = document.getElementById('plot').getBoundingClientRect();
    // The box may run past the plot's right edge, over the controls, as far as the window's; on
    // the left it has the plot's own edge. It goes to the side with more room.
    pinSide = { right: document.documentElement.clientWidth - at.x > at.x - r.left, up: at.y > r.top + r.height / 2 };
  }
  document.getElementById('plot').classList.toggle('pinned', !!pinned);
  const update = { [pinKey]: pinned ? [pinAnnotation(pinned)] : [] };
  // The 3D camera as it stands goes with the update, which would otherwise put the view back
  // to the camera of the last render.
  const scene = document.getElementById('plot')._fullLayout.scene;
  if (pinKey === 'scene.annotations' && scene && scene._scene) update['scene.camera'] = scene._scene.getCamera();
  Plotly.relayout('plot', update);
}
// A click is a press and release without the pointer moving (a press that turns or pans the plot
// is not one). On a point other than the pinned one it pins that point; on the pinned point, or
// where there is no point, it removes the pin. The point is the one Plotly reports for the
// press, or failing that the one under the pointer: in the 3D view Plotly raises its click event
// from inside its drawing loop, on every frame while the button is down, so the event only notes
// the configuration, and the pin changes once, after the release and outside that loop.
let press = null, clickedConfiguration = null, hoveredConfiguration = null;
const eventConfiguration = ev => { const pt = ev.points && ev.points[0]; return (pt && plotted[pt.curveNumber] && plotted[pt.curveNumber][pt.pointNumber]) || null; };
function listenForPins(gd) {
  gd.on('plotly_hover', ev => { hoveredConfiguration = eventConfiguration(ev); });
  gd.on('plotly_unhover', () => { hoveredConfiguration = null; });
  gd.on('plotly_click', ev => { clickedConfiguration = eventConfiguration(ev) || clickedConfiguration; });
  gd.addEventListener('mousedown', e => { press = e.target.closest('.modebar') ? null : { x: e.clientX, y: e.clientY }; clickedConfiguration = null; }, true);
  window.addEventListener('mouseup', e => {
    const at = press;
    press = null;
    if (!at || Math.hypot(e.clientX - at.x, e.clientY - at.y) >= 5) return;
    setTimeout(() => {
      const configuration = clickedConfiguration || hoveredConfiguration;
      clickedConfiguration = null;
      if (configuration && configuration !== pinned) setPin(configuration, at);
      else if (pinned) setPin(null);
    }, 0);
  }, true);
}
// Ticking the hold box freezes the view as it is, from the ranges the plot is
// showing, without re-rendering; unticking it rescales the axes to the plotted
// points at once, keeping the camera for that render.
let keepCameraOnce = false;
document.getElementById('holdcamera').addEventListener('change', e => {
  if (!e.target.checked) { held = null; keepCameraOnce = true; render(); return; }
  const fl = document.getElementById('plot')._fullLayout || {};
  const view = document.querySelector('input[name=view]:checked').value;
  const scale = document.querySelector('input[name=scale]:checked').value;
  const r = a => a && a.range ? a.range.slice() : undefined;
  const sc = fl.scene || {};
  const s = measureKey('second'), t = measureKey('third'), u = unit();
  held = view === '2d'
    ? { scale, view, second: s, third: t, unit: u, x: r(fl.xaxis), y: r(fl.yaxis), z: padded(selected(), t, t !== 'accumulation' && scale === 'log') }
    : { scale, view, second: s, third: t, unit: u, x: r(sc.xaxis), y: r(sc.yaxis), z: r(sc.zaxis) };
});
// The unit a family's merge is counted in, padded with no-break spaces to the longest unit's
// length, so that the counts line up in the table's right-aligned column.
const MERGE_UNIT_WIDTH = Math.max(...Object.values(DATA.merge_units).map(u => u.length));
const mergeUnitPadded = f => DATA.merge_units[f] + '\u00a0'.repeat(MERGE_UNIT_WIDTH - DATA.merge_units[f].length);
// A configuration's label writes a power with a caret, which stays in the data so that labels
// compare as plain text. Where a label is shown, the exponent is a superscript.
const powers = s => s.replace(/\^(-?[\d.]*\d)/g, '<sup>$1</sup>');
// A configuration's label over several lines of the hover text. The label's parts are of three
// kinds: a setting (the hashes, zero knowledge, the floor, grinding), a design choice (the
// Booleanity argument, the soundness regime), and the rest, which are sizes. A line ends where the
// kind changes, so that neighbouring points, which differ in their numbers, break at the same
// places. A line of sizes holds three of them at most, so its breaks do not depend on the numbers'
// lengths; the others, whose text does not vary with a number, are broken at the width.
const LABEL_SETTING = /checking field|transcript$|^(BLAKE3|BLAKE2b-384|Poseidon|SHA3-384|ZK|derived|packed|experimental|batched mask|Zook-style)$|^\d+[‑-]bit$|grinding$/;
const LABEL_DESIGN = /^Booleanity|^multiplication by|extension$|^Johnson bound|^unique decoding|[‑-]bit field$|root$|binders?$/;
const labelKind = part => LABEL_SETTING.test(part) ? 'setting' : LABEL_DESIGN.test(part) ? 'design' : 'size';
function wrapLabel(label, width = 60) {
  const lines = [];
  let line = '', kind = null, count = 0;
  for (const part of label.split(', ')) {
    const k = labelKind(part);
    if (line && (k !== kind || (k === 'size' ? count === 3 : line.length + part.length + 2 > width))) { lines.push(line); line = part; count = 1; }
    else { line = line ? `${line}, ${part}` : part; count++; }
    kind = k;
  }
  if (line) lines.push(line);
  return lines.join('<br>');
}
// The steps a configuration takes for a side's selected transaction, as text after its prover time.
const stepsText = (p, side) => { const n = p[`steps_${side}`]; return n == null ? '' : `${fmt(n)} step${n === 1 ? '' : 's'}`; };
// The hover text's first line, at 125% and raised a little to leave a gap above the second.
// Plotly spaces lines by a fixed amount whatever is on them, so the gap is made by a
// superscript: it is drawn at 70% and raised by 0.6 em of the size around it, here 50%, which
// is 0.3 em of the text's size. The inner size brings the line back to 125%.
const hoverTitle = s => `<span style="font-size:50%"><sup><span style="font-size:${(125 / 0.5 / 0.7).toFixed(1)}%">${s}</span></sup></span>`;
function hover(p, pinned = false) {
  const text = `${hoverTitle(famName(p.family))}<br>${powers(wrapLabel(labelOf(p)))}<br>bytes ${fmt(p.bytes)}<br>prover commitments ${fmtWork(val(p, 'prover'))} ${unitName()}${p.measured ? '' : `<br>accumulation prover ${fmtWork(val(p, 'accumulation_prover'))} ${unitName()}`}<br>decider ${fmtWork(val(p, 'verify'))} ${unitName()}${p.measured ? '' : `<br>accumulation atoms ${p.accumulation}<br>merge circuit ${fmt(p.gates)} ${DATA.merge_units[p.family]}<br>accumulator bytes ${fmt(p.memory)}`}${p.measures && !p.measures.includes('peak_memory') ? '' : `<br>peak fuse bytes ${fmt(p.peak_memory)}`}${p.synthesis === undefined ? '' : `<br>synthesis ${fmtWork(p.synthesis * unitFactor())} ${unitName()}, not in the prover's time`}${txSides().map(side => p[`transaction_${side}`] === null ? '' : `<br>transaction prover, ${side} measure (${txName(side)}):<br>\u00a0\u00a0${fmtWork(val(p, `transaction_${side}`))} ${unitName()} in ${stepsText(p, side)}`).join('')}<br>${CHANGE[p.change]}`;
  // Margins, which Plotly's boxes do not give. At each end of every line, two characters for
  // the hover box and one for the pinned box, which has some padding of its own. Below the
  // hover box's last line, a little space: an invisible space set large and lowered, as a
  // subscript, which Plotly counts in the text's height.
  const pad = '\u00a0'.repeat(pinned ? 1 : 2);
  const lines = text.split('<br>').map(line => `${pad}${line}${pad}`);
  if (!pinned) lines[lines.length - 1] += '<span style="font-size:200%"><sub>\u00a0</sub></span>';
  return lines.join('<br>');
}
function render() {
  // Which hash matches the floor is a choice at the 170-bit floor alone, and only where a
  // matching hash is required.
  const atLevel3 = document.querySelector('input[name=floor]:checked').value === '170';
  // The 170-bit floor has no configurations under an arithmetic hash, whose instances are at
  // 128 bits. Selecting the floor with that option chosen moves the choice to a matching hash.
  if (atLevel3 && hashesChoice() === 'poseidon') document.getElementById('hashesmatching').checked = true;
  const sha3Applies = atLevel3 && hashesChoice() === 'matching';
  document.getElementById('sha3_384').disabled = !sha3Applies;
  document.getElementById('sha3group').classList.toggle('off', !sha3Applies);
  document.getElementById('hashesposeidon').disabled = atLevel3;
  document.getElementById('hashesposeidon').parentElement.classList.toggle('off', atLevel3);
  // Each class, pre-quantum (Pedersen-IPA) and post‑quantum (Akita), has its
  // own frontier, taken among the selected configurations of that class, so
  // that fixing a step rank or a header size gives the frontier at that circuit
  // shape. A collapse box keeps only that class's frontier in the plot; the
  // table always lists both frontiers. The changes a configuration needs are
  // an axis of the dominance test, so the best parameter-only configurations
  // stay on the frontier beside what code or design changes buy.
  const s = measureKey('second'), t = measureKey('third');
  // The two measures are chosen independently; the one chosen on either side is greyed out
  // on the other, except the transaction prover, which both sides may take with their own
  // applications. The application list of each side that has it is shown, one at full width
  // or both side by side; with neither, the second's list shows alone, without naming a measure.
  for (const box of document.querySelectorAll('input[name=second]')) box.disabled = box.value === third() && box.value !== 'transaction';
  for (const box of document.querySelectorAll('input[name=third]')) box.disabled = box.value === second() && box.value !== 'transaction';
  const sides = txSides();
  document.getElementById('txapps').classList.toggle('both', sides.length === 2);
  document.getElementById('txapp2-group').hidden = sides.length > 0 && !sides.includes('second');
  document.getElementById('txapp3-group').hidden = !sides.includes('third');
  // Alone, the list names no measure; side by side, the two eyebrows name only their measures.
  document.querySelector('#txapp2-group .side').hidden = sides.length === 0;
  for (const e of document.querySelectorAll('#txapps .proves')) e.hidden = sides.length === 2;
  // The transaction measure: the selected application, costed in each arithmetization's
  // unit under the hash policy (DATA.applications), in as many steps as the configuration's step
  // holds (step_units, the same unit), rounded up, at the family's per-step commitment cost, or at
  // the configuration's cost per unit where it has one (txWork); one merge per step at the
  // configuration's accumulation prover; and, for the zero-knowledge configurations, the masking
  // work, once a transaction (Akita's masking fold; the hash-based families'
  // masked prover extra).
  // The policy for a configuration with no hashing of its own. Those are at the two lower
  // floors, where a hash that matches the floor is BLAKE3.
  const txPolicy = hashesChoice() === 'poseidon' ? 'poseidon' : 'blake3';
  // The PCD header is the application's choice and applies to every configuration alike: the
  // configurations are priced without one, and the selected header adds its elements at 64 bytes
  // each. A Tachyon transaction or the recovery circuit forces Tachyon's nine; the radio is greyed
  // out meanwhile, and the user's own choice comes back afterwards. The recursive configurations'
  // accumulator memory, which is their proof, is left without the header: at most 576 bytes of
  // hundreds of kbytes.
  const forced = forcedHeader();
  const radios = [...document.querySelectorAll('.header')];
  let header;
  if (forced) header = DATA.tachyon_header;
  else if (lastForced) header = userHeader;
  else header = userHeader = +radios.find(r => r.checked).value;
  lastForced = forced;
  for (const r of radios) { r.disabled = forced; r.checked = +r.value === header; }
  // With no proof-carrying data a transaction is one proof with no merge, and a configuration
  // that has a stand-alone proof's size (nopcd_bytes) is plotted at it.
  const noPcdBox = document.getElementById('nopcd');
  noPcdBox.disabled = sides.length === 0;
  const noPcd = NO_PCD = noPcdBox.checked && sides.length > 0;
  for (const p of DATA.points) {
    if (p.bytes0 === undefined) { p.bytes0 = p.bytes; p.verify0 = p.verify; }
    p.bytes = (noPcd && p.nopcd_bytes != null ? p.nopcd_bytes : p.bytes0) + header * DATA.header_element_bytes;
    p.verify = noPcd && p.nopcd_verify != null ? p.nopcd_verify : p.verify0;
  }
  // BitZ's two families prove a step alone alike, so with no proof-carrying data the one with ARC
  // is left out and the other is named for what it is; a configuration that exists only for
  // such a proof (nopcd_only) is shown only then.
  const famBox = document.querySelector('#fam-bitz_rec');
  if (famBox) famBox.parentElement.lastElementChild.innerHTML = famName('bitz_rec');
  const inMode = p => noPcd ? p.family !== 'bitz_arc' : !p.nopcd_only;
  for (const side of SIDES) {
    const [txKind, txCount] = txSelect(side).value.split(':');
    for (const p of DATA.points) {
      p[`transaction_${side}`] = p.step_prover === null ? null : txWork(p, txKind, txCount ? +txCount : 1, txPolicy, noPcd);
      p[`steps_${side}`] = p.step_prover === null ? null : txStepsFor(p, txKind, txCount ? +txCount : 1, txPolicy, noPcd);
    }
  }
  // The decider for an application. A one-proof configuration's is of the circuit it carries
  // (verify_by_app). With no proof-carrying data any other decider is the whole verification
  // of the one proof: where the configuration's own decider is the check of a commitment's
  // opening and the model has the application's constraints (DATA.verify_piop, Kishu), their
  // evaluation is added. Otherwise the decider does not depend on the application.
  const deciderFor = (p, kind) => p.verify_by_app ? (p.verify_by_app[kind] ?? null)
    : p.verify + (noPcd && p.unit_cost != null ? ((((DATA.verify_piop[kind] || {})[p.arith] || {})[appPolicy(p, txPolicy)]) || 0) : 0);
  const txKinds = sides.map(side => txSelect(side).value.split(':')[0]);
  for (const p of DATA.points) {
    // One value for each application selected, in the sides' order; the plotted decider is
    // the first, which is the only one where the decider is itself a measure.
    p.verify_apps = txKinds.map(kind => deciderFor(p, kind));
    if (p.verify_apps.length && p.verify_apps[0] != null) p.verify = p.verify_apps[0];
  }
  // The no-proof-carrying-data checkbox keeps the configurations that prove each chosen transaction in one step.
  const inOneStep = p => !noPcd || sides.every(side => p[`steps_${side}`] === 1);
  // A configuration with measured transactions is one proof, with none of a merge's measures. It
  // is shown only where a transaction prover is a chosen measure, for an application that it has
  // a circuit for, and the other measure is one that it has.
  const ONE_PROOF_MEASURES = ['transaction', 'verify', 'peak_memory'];
  // An estimated configuration lists the measures it has, which are fewer.
  const hasMeasures = p => !p.measured || (sides.length > 0 && SIDES.every(side => (p.measures || ONE_PROOF_MEASURES).includes(measureOf(side))));
  const all = selected().filter(p => inMode(p) && hasMeasures(p) && (sides.length === 0 || (p.step_prover !== null && sides.every(side => p[`transaction_${side}`] !== null) && inOneStep(p))));
  // With the per-family box ticked, each family's frontier is taken on its own,
  // so that a family dominated by another still shows its best configurations.
  const perFamily = document.getElementById('perfamily').checked;
  const classFrontiers = pq => {
    const cls = all.filter(p => p.pq === pq);
    const groups = perFamily ? [...new Set(cls.map(p => p.family))].map(f => cls.filter(p => p.family === f)) : [cls];
    const front = new Set();
    for (const g of groups) frontierAmong(g, s, t).forEach(p => front.add(p));
    return front;
  };
  const frontPre = classFrontiers(false), frontPost = classFrontiers(true);
  const front = new Set([...frontPre, ...frontPost]);
  // The table also lists every family's own frontier, so that a family
  // dominated within its class still shows its best configurations there.
  const familyOnly = new Set();
  for (const f of order) {
    const fam = all.filter(p => p.family === f);
    frontierAmong(fam, s, t).forEach(p => { if (!front.has(p)) familyOnly.add(p); });
  }
  const collapsePre = document.getElementById('collapse-pre').checked;
  const collapsePost = document.getElementById('collapse-post').checked;
  const pts = all.filter(p => p.pq ? (!collapsePost || frontPost.has(p)) : (!collapsePre || frontPre.has(p)));
  const view = document.querySelector('input[name=view]:checked').value;
  const scale = document.querySelector('input[name=scale]:checked').value;
  const ink = css.getPropertyValue('--ink').trim(), muted = css.getPropertyValue('--muted').trim(), rule = css.getPropertyValue('--rule').trim(), surface = css.getPropertyValue('--surface').trim();
  const traces = [];
  // Marker size in the 2D view: the logarithm of the third measure over the
  // plotted points, from 5 to 22 pixels, so that the sizes read across any
  // selection and the largest merges do not swamp the plot.
  const logv = p => Math.log10(Math.max(1, p[t]));
  let lo = Infinity, hi = -Infinity;
  for (const p of pts) { const v = logv(p); if (v < lo) lo = v; if (v > hi) hi = v; }
  const markerSize = p => hi > lo ? 5 + 17 * Math.min(1, Math.max(0, (logv(p) - lo) / (hi - lo))) : 10;
  const u = unit(), uname = unitName();
  // The families list's swatches follow the plot's marker sizes: each is the
  // family's median marker size among its plotted points under the current
  // third measure, capped so that the list stays legible.
  for (const f of order) {
    const sizes = pts.filter(p => p.family === f).map(markerSize).sort((a, b) => a - b);
    const px = Math.min(18, Math.round(sizes[Math.floor(sizes.length / 2)] || 10));
    document.querySelectorAll(`#fam-${f} ~ .swatches .swatch`).forEach(s => { s.style.width = px + 'px'; s.style.height = px + 'px'; });
  }
  plotted = [];
  for (const f of order) {
    const sub = pts.filter(p => p.family === f);
    plotted.push(sub);
    const base = { name: famName(f), text: sub.map(p => hover(p)), hoverinfo: 'text', marker: { color: color(f), opacity: f === 'ragu_pedersen' ? 0.55 : 0.9 } };
    if (view === '2d') {
      traces.push({ ...base, type: 'scatter', mode: 'markers', x: sub.map(p => p.bytes), y: sub.map(p => val(p, s)),
        marker: { ...base.marker, symbol: sub.map(p => SYMBOL[p.change]), size: sub.map(markerSize), line: { width: sub.map(p => front.has(p) ? 2 : 0), color: css.getPropertyValue('--accent').trim() } } });
    } else {
      traces.push({ ...base, type: 'scatter3d', mode: 'markers', x: sub.map(p => p.bytes), y: sub.map(p => val(p, s)), z: sub.map(p => val(p, t)),
        marker: { ...base.marker, symbol: sub.map(p => SYMBOL[p.change]), size: sub.map(p => front.has(p) ? 7 : 4), line: { width: sub.map(p => front.has(p) ? 2 : 0), color: css.getPropertyValue('--accent').trim() } } });
    }
  }
  // A small cross marks the centre of each large marker in the 2D view, so
  // that it can be read against the axes; black on light markers, and the
  // background colour on the near-black family.
  if (view === '2d') {
    const big = pts.filter(p => markerSize(p) > 16);
    if (big.length) {
      const crossColor = big.map(p => p.family === 'plonky3_gold_arc' ? surface : '#000');
      traces.push({ type: 'scatter', mode: 'markers', x: big.map(p => p.bytes), y: big.map(p => val(p, s)), hoverinfo: 'skip', showlegend: false,
        marker: { symbol: 'cross-thin', size: 5, color: crossColor, line: { width: 0.8, color: crossColor } } });
    }
  }
  const axis = t => ({ title: { text: t }, gridcolor: rule, zerolinecolor: rule, color: muted, tickfont: { family: 'IBM Plex Mono, monospace' } });
  const layout = { paper_bgcolor: surface, plot_bgcolor: surface, font: { family: 'IBM Plex Sans, system-ui, sans-serif', color: ink, size: 13 },
    // No in-plot legend: the families list beside the plot carries the colour
    // swatches, and a legend inside the plot changes the plot area whenever it
    // reflows.
    margin: { l: 70, r: 20, t: 20, b: 90 }, showlegend: false, hoverlabel: { align: 'left', font: { family: 'IBM Plex Mono, monospace', size: 12 } } };
  // Holding the view freezes the axis ranges, so that a selection only adds
  // or removes points, and a constant uirevision keeps the camera and any
  // zoom across re-renders. The ranges are captured when the box is ticked
  // (see below), so ticking it moves nothing; a change of scale or of view
  // needs new ranges, taken from the plotted points. Without the hold, the
  // ranges follow the plotted points and a fresh uirevision resets the
  // camera. The 3D scene cannot autorange a single point, or equal values on
  // a log axis, so its ranges are always set explicitly, with padding.
  const hold = document.getElementById('holdcamera').checked;
  // With the hold on, the 3D camera is read from the live figure and passed back
  // explicitly, so that it stays put whatever Plotly's own persistence decides
  // when the traces change under it.
  const live = document.getElementById('plot')._fullLayout || {};
  const camera = (hold || carryCamera) && live.scene && live.scene.camera ? JSON.parse(JSON.stringify(live.scene.camera)) : undefined;
  const aspect = (hold || carryCamera) && live.scene && live.scene.aspectmode === 'manual' && live.scene.aspectratio ? { ...live.scene.aspectratio } : undefined;
  carryCamera = false;
  const orbit = !!(live.scene && live.scene.dragmode === 'orbit');
  const log = scale === 'log';
  // Prover work, gates and decider work span orders of magnitude; atoms do not.
  const logFor = m => m !== 'accumulation' && log;
  const ylog = logFor(s), zlog = logFor(t);
  if (hold) {
    if (held && held.scale === scale && held.view === view && held.second === s && held.third === t && held.unit !== u) {
      // A change of work unit multiplies an axis in work units (prover,
      // decider or transaction) by a constant. Carry the held ranges across
      // it, so that the picture does not move: in log scale the ranges are
      // log10 values, so the constant adds.
      const f = (u === 'ms' ? 1 / 3e6 : 1) / (held.unit === 'ms' ? 1 / 3e6 : 1);
      const carry = (r, isLog) => r && (isLog ? r.map(v => v + Math.log10(f)) : r.map(v => v * f));
      held = { ...held, unit: u, y: WORK_MEASURES.includes(s) ? carry(held.y, ylog) : held.y, z: WORK_MEASURES.includes(t) ? carry(held.z, zlog) : held.z };
    }
    if (!held || held.scale !== scale || held.view !== view || held.second !== s || held.third !== t || held.unit !== u) {
      held = { scale, view, second: s, third: t, unit: u, x: padded(pts, 'bytes', log), y: padded(pts, s, ylog), z: padded(pts, t, zlog) };
    }
  } else {
    held = null;
  }
  // Without the hold, every axis takes a padded range over the plotted points, in
  // both views: Plotly's own autorange gives a point at the edge of the data no
  // margin, so a lone frontier point at the far right could be lost or clipped.
  const rx = held ? held.x : padded(pts, 'bytes', log);
  const ry = held ? held.y : padded(pts, s, ylog);
  const rz = held ? held.z : padded(pts, t, zlog);
  // A constant uirevision keeps the camera and any zoom across re-renders;
  // the untick render keeps it for one more render so that the camera stays
  // while the axes rescale.
  layout.uirevision = hold || keepCameraOnce ? 'hold' : String(Date.now());
  if (view === '2d') {
    layout.xaxis = { ...axis('compressed proof bytes'), type: scale, range: rx, autorange: false };
    layout.yaxis = { ...axis(measureTitle(s)), type: ylog ? 'log' : 'linear', range: ry, autorange: false };
  } else {
    sceneTitles = ['proof bytes', measureTitle(s, true), measureTitle(t, true)];
    layout.scene = { xaxis: { ...axis(''), type: scale, range: rx }, yaxis: { ...axis(''), type: ylog ? 'log' : 'linear', range: ry }, zaxis: { ...axis(''), type: zlog ? 'log' : 'linear', range: rz }, aspectmode: 'manual', aspectratio: aspect || { x: FIRST_SCALE, y: FIRST_SCALE, z: FIRST_SCALE }, bgcolor: surface, dragmode: orbit ? 'orbit' : 'turntable', camera: { ...eyeAtDistance(camera || DEFAULT_CAMERA, cameraScale(plotWidth()), !orbit), projection: { type: document.getElementById('ortho').checked ? 'orthographic' : 'perspective' } } };
    layout.margin = { l: 0, r: 0, t: 0, b: 0 };
  }
  keepCameraOnce = false;
  // The pin, if its configuration is still plotted. A position on a logarithmic axis is given as
  // its logarithm.
  if (pinned && !pts.includes(pinned)) pinned = null;
  document.getElementById('plot').classList.toggle('pinned', !!pinned);
  const at = (v, isLog) => isLog ? Math.log10(v) : v;
  pinAnnotation = configuration => {
    const { bg, ink } = pinColours(color(configuration.family));
    const a = { text: hover(configuration, true), x: at(configuration.bytes, log), y: at(val(configuration, s), ylog), align: 'left', xanchor: pinSide.right ? 'left' : 'right', yanchor: pinSide.up ? 'bottom' : 'top', showarrow: true, arrowhead: 0, arrowwidth: 1, arrowcolor: ink === '#fff' ? bg : muted, ax: pinSide.right ? 30 : -30, ay: pinSide.up ? -30 : 30,
      bgcolor: bg, bordercolor: bg, borderpad: 5, font: { family: 'IBM Plex Mono, monospace', size: 12, color: ink } };
    if (view !== '2d') a.z = at(val(configuration, t), zlog);
    return a;
  };
  pinKey = view === '2d' ? 'annotations' : 'scene.annotations';
  (view === '2d' ? layout : layout.scene).annotations = pinned ? [pinAnnotation(pinned)] : [];
  Plotly.react('plot', traces, layout, { responsive: true, displaylogo: false }).then(gd => {
    if (!pinListening) { listenForPins(gd); listenForWheel(gd); pinListening = true; }
    requestAxisText(gd);
    if (!gd._axisTextListening) { gd.on('plotly_relayouting', () => requestAxisText(gd)); gd.on('plotly_relayout', () => requestAxisText(gd)); gd._axisTextListening = true; }
  });
  plotWidthRendered = plotWidth();
  // The plot's box changes width without a window resize when the book's sidebar opens or
  // closes; the responsive option watches the window only, so watch the box itself, and move
  // the camera's eye with the width.
  if (!plotResizer) {
    let frame;
    plotResizer = new ResizeObserver(() => {
      cancelAnimationFrame(frame);
      frame = requestAnimationFrame(() => {
        const w = plotWidth(), fl = document.getElementById('plot')._fullLayout;
        const live = fl && fl.scene && fl.scene.camera;
        if (live && plotWidthRendered && w !== plotWidthRendered) {
          const f = cameraScale(w) / cameraScale(plotWidthRendered);
          if (f !== 1) Plotly.relayout('plot', { 'scene.camera.eye': scaledEye(live.eye, f) });
        }
        plotWidthRendered = w;
        Plotly.Plots.resize('plot');
      });
    });
    plotResizer.observe(document.getElementById('plot'));
  }
  const tbody = document.querySelector('#table tbody');
  tbody.innerHTML = '';
  const configurations = [...front, ...familyOnly].sort((a, b) => a.bytes - b.bytes);
  for (const p of configurations) {
    const tr = document.createElement('tr'); tr.className = 'frontier';
    tr.innerHTML = `<td><span class="swatch ${SYMBOL[p.change]}" style="background:${COLORS[p.family]}"></span> ${famName(p.family)}</td><td>${powers(labelOf(p))}</td><td class="num">${fmt(p.bytes)} bytes</td><td class="num">${fmtWork(val(p, 'prover'))} ${uname}</td><td class="num">${p.measured ? '' : `${fmtWork(val(p, 'accumulation_prover'))} ${uname}`}</td><td class="num">${!sides.length && p.verify_by_app ? 'needs an application to be selected' : p.verify_apps.length === 2 && p.verify_apps[0] !== p.verify_apps[1] ? p.verify_apps.map(v => v == null ? '' : `${fmtWork(v * unitFactor())} ${uname}`).join(' / ') : `${fmtWork(val(p, 'verify'))} ${uname}`}</td><td class="num">${p.step_prover === null ? '' : sides.map(side => p[`transaction_${side}`] === null ? '' : `${fmtWork(val(p, `transaction_${side}`))} ${uname}<br>(${stepsText(p, side)})`).join(' / ')}</td><td class="num">${p.measured ? '' : `${fmt(p.memory)} bytes`}</td><td class="num">${p.measures && !p.measures.includes('peak_memory') ? '' : `${fmt(p.peak_memory)} bytes`}</td><td class="num">${p.measured ? '' : `${p.accumulation} atoms`}</td><td class="num">${p.measured ? '' : `${fmt(p.gates)} ${mergeUnitPadded(p.family)}`}</td><td class="num">${p.measured ? '' : p.folded}</td><td>${p.pasta_arith}</td><td>${ASSUMPTION[p.family]}</td><td>${CHANGE[p.change]}</td><td>${p.basis}</td><td>${front.has(p) ? 'overall' : 'family'}</td>`;
    tbody.appendChild(tr);
  }
  if (!configurations.length) tbody.innerHTML = '<tr><td colspan="16">No family selected.</td></tr>';
  const table = document.getElementById('table');
  if (table.dataset.sortCol !== undefined) sortTable(table, +table.dataset.sortCol, table.dataset.sortDir);
}
// Every table sorts by a clicked column, numerically where the cells start with a
// number (the unit that follows it, such as "bytes" or "ms", is ignored); a second click on the
// same column reverses the order.
function sortTable(table, col, dir) {
  const tbody = table.tBodies[0];
  const text = r => (r.cells[col] ? r.cells[col].textContent : '').trim();
  const num = s => { const m = s.match(/^-?(?:\d[\d,]*)?(?:\.\d+)?(?:e[+-]?\d+)?/i); const n = m && m[0] !== '' && m[0] !== '-' ? Number(m[0].replace(/,/g, '')) : NaN; return isNaN(n) ? null : n; };
  const rows = [...tbody.rows];
  rows.sort((a, b) => {
    const sa = text(a), sb = text(b), na = num(sa), nb = num(sb);
    const c = na !== null && nb !== null ? na - nb : sa.localeCompare(sb);
    return dir === 'desc' ? -c : c;
  });
  rows.forEach(r => tbody.appendChild(r));
  [...table.tHead.rows[0].cells].forEach((th, i) => {
    th.classList.toggle('sorted-asc', i === col && dir === 'asc');
    th.classList.toggle('sorted-desc', i === col && dir === 'desc');
  });
}
document.querySelectorAll('table').forEach(table => {
  [...table.tHead.rows[0].cells].forEach((th, i) => th.addEventListener('click', () => {
    const dir = table.dataset.sortCol === String(i) && table.dataset.sortDir === 'asc' ? 'desc' : 'asc';
    table.dataset.sortCol = String(i);
    table.dataset.sortDir = dir;
    sortTable(table, i, dir);
  }));
});
document.querySelectorAll('.fam, .step-rank, .header, .packing, #paramsonly, #zk, #ortho, input[name=hashes], #sha3_384, input[name=second], input[name=third], input[name=view], input[name=scale], input[name=floor], input[name=hashlevel], input[name=tolerance], #grind, #txapp2, #txapp3, #nopcd, input[name=unit], #collapse-pre, #collapse-post, #perfamily').forEach(e => e.addEventListener('change', render));
window.matchMedia('(prefers-color-scheme: dark)').addEventListener('change', render);
// The book switches themes by changing the root element's class.
new MutationObserver(render).observe(document.documentElement, { attributes: true, attributeFilter: ['class'] });
render();
})(window.PARETO_DATA);
