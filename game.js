{
const $ = id => document.getElementById(id);
const stage = $('stage'), card = $('card'), cv = $('snow'), g = cv.getContext('2d');
const calm = matchMedia('(prefers-reduced-motion: reduce)').matches;
const KEY = 'snowman-evening-v1';
const TAU = Math.PI * 2;
const FONT = '600 15px ui-rounded, "SF Pro Rounded", "Segoe UI Variable Text", system-ui, sans-serif';

// ---- Tuning ---------------------------------------------------------------
const CELL = 4;            // width of one snow column, px
const THIN = 3;            // snow left behind by a rolling ball
const DEEP = 46;           // columns stop growing here
const GAIN = 1.15;         // ball area gained per unit of snow area picked up
const OVERLAP = 0.86;      // how deeply stacked balls sink into each other
const TOP_HEAVY = 1.2;     // a ball may be at most this much larger than the one below
const MAX_BALLS = 40;
const THROW = 480;         // released faster than this, a ball is thrown and bursts on impact
const SMASH = 260;         // two loose balls meeting faster than this, sideways, both break
const FALL = [              // flakes per 1000 px of width, fall speed, wind, snow per flake
  { n: 80, v: 42, wind: 6, add: 34 },
  { n: 170, v: 62, wind: 14, add: 34 },
  { n: 480, v: 150, wind: 120, add: 20 },
];
const LONELY = [45, 90];   // seconds a single snowman waits before it makes itself a friend
const LULL = [30, 50];     // seconds nobody touches the game before the snowmen start to sing
const ENCORE = [120, 200]; // and the pause before they sing again
const MUSE = [70, 110];    // seconds before somebody recites a poem
const REST = [110, 190];   // and the pause before the next one
const SORROW = 2;           // after so many songs the next poem is the sad one
const PAUSE = [10, 20];    // seconds of quiet after two of them have talked
const PLAY = [220, 290];   // seconds between the little scenes: snowballs, hide-and-seek, a shooting star, a whisper game
const COZY = [90, 150];    // and between the hugs that need no other reason
const FRIENDS = 1500;      // two who have said hello do not say it again for so long
const AWAY = 6 * 3600e3;   // after so many milliseconds without the player they are glad to see them again
const GAZE = 3;            // seconds the snowmen keep watching a pointer that does not move
const HATS = 7;            // hat styles; the value HATS means bare-headed
const EARMUFFS = 4;        // the one hat that can't be tipped
const PALETTE = [          // main, dark and light shade of each outfit
  ['#e8704f', '#b34d31', '#ffdccd'], ['#3f8f8a', '#2d6865', '#d5ebe6'], ['#d9a53a', '#a5771c', '#fbe9c0'],
  ['#c23b43', '#8c2731', '#f7d4d3'], ['#5f78c4', '#435799', '#dbe2f7'], ['#9a5a9e', '#713f76', '#f0dbf1'],
];
const FEATURES = { color: PALETTE.length, eyes: 4, nose: 4, mouth: 4, neck: 4, btn: 3, blush: 2, arms: 2, talk: 5, name: 14 };  // variants of each; as many names in every language

// ---- State ----------------------------------------------------------------
let W = 0, H = 0, L = 0, R = 0, top = 0;   // viewport, and the ledge's edges
let h = new Float32Array(0);               // snow depth per column
let balls = [], flakes = [], bits = [], hearts = [], hum = [];
let lastLook = null, lastHat = null, ids = 0;
let falls = [], landings = [], notice = null;   // who just dropped off the ledge or landed after a toss
let byes = [];                                  // who is waving or clapping about it
const pairs = new Map();                   // neighbouring snowmen and what they are up to
let fall = 0, held = null, press = null, snap = null, time = 0;
const mouse = { x: 0, y: 0, seen: false, touch: false, rest: Infinity, at: -99 };   // rest: when a lifted finger stops counting, at: when it last moved
let sound = true;                          // may the snowmen be heard singing?
let lang = 'uk', T = WORDS.uk;             // the words in use, see words.js
const code = text => [...text].reduce((n, ch) => (n * 31 + ch.codePointAt()) | 0, 7);   // a short sign to remember a joke by
for (const words of Object.values(WORDS)) words.jokes = Object.entries(words.chats).flatMap(([on, list]) => list.map(c => ({ ...c, on, id: code((c.ha ?? c.oh ?? c.say).join()) })));

CanvasRenderingContext2D.prototype.roundRect ??= function (x, y, w, h, r) {   // missing in Safari 15, so on older iPads and iPhones
  r = Math.min(r, Math.abs(w) / 2, Math.abs(h) / 2);
  this.moveTo(x + r, y); this.arcTo(x + w, y, x + w, y + h, r); this.arcTo(x + w, y + h, x, y + h, r); this.arcTo(x, y + h, x, y, r); this.arcTo(x, y, x + w, y, r); this.closePath();
};
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const rnd = (a, b) => a + Math.random() * (b - a);
const maxR = () => Math.min(clamp((R - L) * 0.075, 34, 66), Math.max(24, top / 5.2));   // three such balls with a hat fit under the top of the page

// ---- Snow on the ledge ----------------------------------------------------
const depth = x => {
  if (x <= L || x >= R) return 0;
  const f = clamp((x - L) / CELL - 0.5, 0, h.length - 1), i = Math.floor(f);
  const v = h[i] + ((h[i + 1] ?? h[i]) - h[i]) * (f - i);
  const d = Math.min(x - L, R - x);
  return d < 20 ? v * Math.sqrt(1 - (1 - d / 20) ** 2) : v;
};
const surf = x => top - depth(x);
const restY = (x, r) => {
  let s = 0;
  for (let k = -2; k <= 2; k++) s += surf(clamp(x + k * r * 0.25, L + 1, R - 1));
  return s / 5 - r + Math.min(5, r * 0.12);
};
const deposit = (x, area, spread) => {
  const c = (x - L) / CELL, s = Math.max(1, spread / CELL);
  const a = Math.max(0, Math.floor(c - 2 * s)), b = Math.min(h.length - 1, Math.ceil(c + 2 * s));
  const weight = i => Math.exp(-(((i - c) / s) ** 2));
  let sum = 0;
  for (let i = a; i <= b; i++) sum += weight(i);
  if (sum) for (let i = a; i <= b; i++) h[i] = Math.min(DEEP + 24, h[i] + area / CELL * weight(i) / sum);
};
const relax = () => {       // steep banks slump sideways
  for (let i = 1; i < h.length; i++) {
    const d = h[i] - h[i - 1], over = Math.abs(d) - 2.6;
    if (over > 0) { const m = Math.sign(d) * over * 0.25; h[i] -= m; h[i - 1] += m; }
  }
  for (let i = 1; i < h.length - 1; i++) {   // and sharp ridges round off
    const bend = h[i] - (h[i - 1] + h[i + 1]) / 2;
    if (Math.abs(bend) > 0.25) { const m = bend * 0.12; h[i] -= m; h[i - 1] += m / 2; h[i + 1] += m / 2; }
  }
};
const cover = (b, dx) => {  // a head taken off does not grow; rolled all the way round, its face and hat are under the snow, and it is a snowball like any other
  if ((b.turned += Math.abs(dx) / b.r) < TAU) return;
  b.look = b.hat = null; b.turned = 0; puff(b.x, b.y, 22, 130);
};
const gather = (b, dx) => { // rolling picks up the snow under the ball
  const half = Math.max(8, b.r * 0.6), take = clamp(Math.abs(dx) / half, 0, 1) * 0.8;
  const a = Math.max(0, Math.floor((b.x - half - L) / CELL)), z = Math.min(h.length - 1, Math.floor((b.x + half - L) / CELL));
  let area = 0;
  for (let i = a; i <= z; i++) {
    const m = Math.max(0, h[i] - THIN) * take;
    h[i] -= m; area += m * CELL;
  }
  b.r = Math.min(maxR(), Math.sqrt(b.r ** 2 + area * GAIN / Math.PI));
};

// ---- Snowballs and stacks -------------------------------------------------
const makeBall = (x, y, r, hat = null, seed = Math.random() * 100) =>
  ({ x, y, r, hat, seed, vx: 0, vy: 0, a: 0, on: null, kid: null, ground: false, hop: 0,
    id: ids++, look: null, tx: 0, ty: 0, act: null, lean: 0, thrown: false, broken: false, carry: null, spot: null, aloft: false, fell: false, trip: null, came: -99, stay: 0, stuck: 0, flying: false, work: false, turned: 0 });
const chain = b => { while (b.on) b = b.on; const c = []; for (; b; b = b.kid) c.push(b); return c; };
const slotY = (p, b) => p.y - (p.r + b.r) * OVERLAP;
const fits = (b, p) => !p.kid && b.r <= p.r * TOP_HEAVY;
const detach = b => { if (b.on) { b.on.kid = null; b.on = null; } };
const puff = (x, y, n, power) => {
  if (calm) n = Math.ceil(n / 4);
  for (let i = 0; i < n; i++) bits.push({ x, y, vx: rnd(-1, 1) * power, vy: rnd(-1.1, 0.1) * power, r: rnd(1, 3.2), t: rnd(0.4, 0.9) });
};
const attach = (b, p) => {
  b.on = p; p.kid = b; b.vx = b.vy = b.turned = 0; b.ground = false; chain(b)[0].bare = 0;
  const all = chain(b), head = all[all.length - 1];
  if (p.look && !head.look) { head.look = p.look; p.look = null; }
  if (p.hat !== null && head.hat === null) { head.hat = p.hat; p.hat = null; }
  puff(p.x, p.y - p.r * 0.8, 8, 70);
  if (all.length >= 3 && head.hat === null) {
    head.hat = newHat();
    puff(head.x, head.y, 26, 170);
    if (!project?.parts.includes(head)) introduce(head, T.born);   // a friend made by a snowman has its own words
    if (!calm) all[0].hop = 1;
  }
};
const crumble = b => {
  const kid = b.kid;
  detach(b);
  if (kid) detach(kid);
  if (b.x > L && b.x < R) deposit(b.x, Math.PI * b.r ** 2 / GAIN, b.r * 1.3);
  puff(b.x, b.y, 22, 130);
  balls = balls.filter(o => o !== b);
};
const loose = b => !b.on && !b.kid;
const burst = b => {        // chunks keep some of the ball's speed; the snow lands on the ledge
  const { x, y, r, vx, vy } = b, from = bits.length, near = loose(b) && r > maxR() * 0.4 && Math.random() < 0.3 && nearest(b);
  if (near) sorry(near);
  crumble(b);
  puff(x, y, Math.round(14 + r * 0.8), 190);
  for (const p of bits.slice(from)) {
    p.x += rnd(-0.6, 0.6) * r; p.y += rnd(-0.6, 0.6) * r; p.r *= rnd(1, 2); p.t += 0.3;
    p.vx += vx * 0.3; p.vy -= Math.abs(vy) * 0.12;
  }
};
const candidate = (b, drop = 0) => {   // drop: how far above the spot still counts
  let best = null, near = Infinity;
  const own = chain(b);
  for (const p of balls) {
    if (own.includes(p) || !fits(b, p)) continue;
    const dx = b.x - p.x, dy = b.y - slotY(p, b);
    const d = Math.hypot(dx, dy < 0 && Math.abs(dx) < p.r * 0.7 ? Math.min(0, dy + drop) : dy);
    if (d < Math.max(28, p.r * 0.85) && d < near) { near = d; best = p; }
  }
  return best;
};

// ---- What snowmen look like, look at, and do together ---------------------
const newLook = () => {     // differs from the last snowman in every feature, and favours unused ones
  const others = balls.filter(b => b.look && !b.kid).map(b => b.look), look = {};
  for (const f in FEATURES) look[f] = choose(FEATURES[f], others.map(o => o[f]), lastLook?.[f]);
  return lastLook = look;
};
const choose = (n, used, last) => {
  const count = i => used.filter(u => u === i).length;
  const free = [...Array(n).keys()].filter(i => i !== last), least = Math.min(...free.map(count));
  const best = free.filter(i => count(i) === least);
  return best[Math.floor(Math.random() * best.length)];
};
const newHat = () => lastHat = choose(HATS, balls.filter(b => !b.kid && b.hat !== null).map(b => b.hat), lastHat);
const snowmen = () => balls.filter(b => !b.on && b.kid && b !== held).map(chain).filter(c => c[c.length - 1].look);

const pick = list => list[Math.floor(Math.random() * list.length)];
const pickBy = (list, weight) => { let n = Math.random() * list.reduce((sum, v) => sum + weight(v), 0); return list.find(v => (n -= weight(v)) < 0) ?? list.at(-1); };
// Every snowman has a name and a character, and each character has some words of its own: `names` and `kinds` in words.js.
const KINDS = ['joker', 'dreamer', 'grumbler', 'west', 'north'], DIALECTS = KINDS.slice(3);   // the values of look.talk; whoever speaks a dialect always prefers his own words
const kind = b => b && KINDS[chain(b).at(-1).look?.talk];
const speaks = (who, b, other) => who === 'any' || (who === 'other' ? kind(b) !== kind(other) : kind(b) === who);   // see `talk` in words.js
const called = b => T.names[b && chain(b).at(-1).look?.name]?.split(' ');   // the name, and how the others call him
const fill = (text, me, you) => text.replace(/\{(me|name|you)\}/g, (_, k) => k === 'me' ? called(me)[0] : k === 'name' ? called(you)[0] : called(you).at(-1));
const word = (list, me, you) => {   // one of the lines with the names in it; those with a name are left out if nobody goes with it
  const fits = list.filter(t => (called(me) || !t.includes('{me}')) && (called(you) || !/\{(you|name)\}/.test(t)));
  return fits.length ? fill(pick(fits), me, you) : '';
};
const phrase = (b, key, you) => {
  const own = T.kinds[kind(b)]?.[key];
  return own && (DIALECTS.includes(kind(b)) || Math.random() < 0.6) && word(own, b, you) || word(T[key], b, you);
};
const NEAR = 1.1, HUG = 0.6;   // widest gap, as a share of both base radii, for a greeting and for a hug
const EVEN = 0.78;             // neighbours hug if the shorter one is at least this share of the taller one
const TINY = 0.6;              // and it gets picked up if it is no more than this; in between they only talk
const smooth = k => { k = clamp(k, 0, 1); return k * k * (3 - 2 * k); };
const tall = c => c[0].r + c.at(-1).r + c.slice(1).reduce((sum, b) => sum + (b.r + b.on.r) * OVERLAP, 0);
const cuddle = (pair, gap) => {   // 'hug', 'lift' or null when neither would work
  if (gap > HUG) return null;
  const [small, big] = [...pair].sort((a, b) => tall(a) - tall(b));
  if (tall(small) >= tall(big) * EVEN) return 'hug';
  return tall(small) <= tall(big) * TINY && small[0].r <= big.at(-2).r * 0.8 ? 'lift' : null;
};
const shake = b => calm ? 0 : Math.sin(time * 15) * b.r * 0.045;   // from laughing
const wave = (head, say) => ({ say, kind: head.hat !== null && head.hat < HATS && head.hat !== EARMUFFS && Math.random() < 0.5 ? 'tip' : 'wave' });

// The moments a conversation can wait for, see `chats` in words.js.
const wears = c => c.at(-1).hat !== null && c.at(-1).hat < HATS;
const watched = () => mouse.seen && (!!held || time - mouse.at < GAZE);
const just = {}, since = what => time - (just[what] ?? -999);   // when they last played something, and who was sad
const MOMENTS = {          // a speaks first
  arrow: () => watched() && !mouse.touch,
  finger: () => mouse.touch,
  blizzard: () => fall === 2,
  quiet: () => fall === 0,
  hat: (a, b) => wears(b),
  bare: (a, b) => !wears(b),
  short: (a, b) => tall(a) < tall(b) * 0.85,
  fall: () => time - lastFall < 25,
  two: () => snowmen().length === 2,
  crowd: () => snowmen().length > 3,
  twigs: (a, b) => !b.at(-1).look.arms,
  mittens: (a, b) => b.at(-1).look.arms === 1,
  moustache: (a, b) => b.at(-1).look.mouth === 3,
  glasses: (a, b) => b.at(-1).look.eyes === 3,
  button: (a, b) => b.at(-1).look.nose === 2,
  longNose: (a, b) => b.at(-1).look.nose === 3,
  sung: () => time - lastCarol < 60,
  told: () => since('told') < 60,
  cheered: (a, b) => b[0] === just.poet && since('cheered') < 90,
  peace: () => since('peace') < 60,
  hid: () => since('hid') < 60,
  star: () => since('star') < 60,
  thrown: () => time - lastShot < 40,
  newcomer: () => time - lastBorn < 60 && snowmen().length > 2,
  late: () => { const h = new Date().getHours(); return h > 20 || h < 5; },
  newyear: () => { const d = new Date(), m = d.getMonth(), n = d.getDate(); return (m === 11 && n > 30) || (m === 0 && n < 8); },
  holidays: () => { const d = new Date(), m = d.getMonth(); return m === 11 || (m === 0 && d.getDate() < 20); },
};
const JUST = ['sung', 'told', 'cheered', 'peace', 'hid', 'star', 'thrown', 'newcomer', 'fall'];   // something that just happened, so it is what everybody talks about
const met = new Map();                     // which two have said hello to each other, and when
const pals = pair => pair.map(c => c.at(-1).id).sort().join();
let recent = [], remarks = [], lastFall = -99, lastBorn = -99, lastNear = -99, wander = 14, mutter = 9, fidget = 6;
const running = () => [...pairs.values()].filter(p => p.on), talking = () => running().some(p => p.on.close !== 'hug');
let breath = 0, quiet = 0; // a pause after each conversation, before the next one, and how long nobody has said a word
let thread = null;         // the two who are talking: they stay on one subject for a joke or two, and nobody interrupts them
let promise = null;        // whoever has offered a joke has to tell one
let stale = [], cozy = rnd(60, 100);       // what the last conversations were about; time until somebody feels like a hug
let empty = 0;             // how long there has been nothing on the snow
let skill = 3, lesson = 10, lessons = 0;   // what the player can do: 0 nothing yet, 1 roll a ball, 2 stack them, 3 change a hat; time until the snowmen explain the next step
let alone = rnd(...LONELY), project = null;   // time until a single snowman gets bored, and the friend it is making

const remark = (b, say, wait = 0, how = 'talk', look = null) => { // one snowman comments on something that just happened; without words it is only a gesture
  const head = chain(b).at(-1), r = { head, say, how, look, t: -wait, len: (how === 'talk' ? 1.5 : 2.2) + say.length * 0.04 };
  remarks = [...remarks.filter(r => r.head !== head), r];
  return r;
};
let noticed = -99, asked = -99, mourned = -99, twinned = -99;   // when they last had a word about what the player is doing, asked whose ball it is, were sorry for one, and found out that two have the same hat
const notes = (b, key, wait = 0) => {      // not all the time, or it would get on one's nerves
  if (!b || time - noticed < 55) return;
  noticed = time; remark(b, word(T.child[key], b), wait);
};
const nearest = (o, men = snowmen()) => men.filter(c => !c.includes(o) && c[0] !== chain(o)[0]).sort((a, b) => Math.abs(a[0].x - o.x) - Math.abs(b[0].x - o.x))[0]?.[0];
const showing = () => carol || poem || scene || scare;   // then nobody else says a word
let tickled = null, giggled = -99, laughed = -99, lastLost = -99, reply = null;   // who was tickled last; when somebody said that it tickles, when a neighbour asked for it too, when a head was taken off; the last answer to the sound button
const tickle = b => {
  const root = chain(b)[0], head = chain(b).at(-1), now = remarks.find(r => r.head === head && r.over), grumpy = kind(head) === 'grumbler';
  puff(b.x, b.y - b.r * 0.5, 4, 60);
  if (project?.man === root) return;
  if (!calm && root.ground && !root.trip) root.hop = 1;
  if (showing()) return;
  const on = tickled?.head === head && time - tickled.at < 12 ? tickled : { head, n: 0, from: -9 }, first = !on.n++;
  tickled = on; on.at = time;
  if (now && now.t < now.len - 0.4 && time - on.from < (now.how === 'laugh' ? 2.4 : 0.8)) { now.t = Math.min(now.t, 0.6); return; }   // still at it
  on.from = time;
  const list = grumpy ? first ? [T.tickle.grumbler] : T.kinds.grumbler.caved : first && time - giggled > 25 ? T.tickle.ha : T.laugh;
  if (list === T.tickle.ha) giggled = time;
  remark(head, pick(list.filter(l => l !== now?.say)), 0, grumpy && first ? 'hips' : 'laugh').over = true;
  const near = nearest(root);
  if (first && near && Math.abs(near.x - root.x) < 420 && time - laughed > 40) { laughed = time; remark(near, T.tickle.me, 1.6, 'wave', head); }
};
// Something that happens to everybody: a blizzard, a photo, the world upside down. Whoever is free strikes the same pose for a while, and one or two say something.
// A song, a poem or a little scene goes on as if nothing had happened.
let ado = null;
const stir = (kind, len, lines, more) => {
  const men = shuffled(snowmen().filter(c => !c[0].trip && !c[0].work && !c[0].aloft));
  if (showing() || !men.length) return;
  for (const p of running()) if (!p.on.close) { p.on = null; p.wait = rnd(3, 6); }
  thread = promise = null; breath = Math.max(breath, len + rnd(1, 3)); remarks = [];
  ado = { kind, t: 0, len, ...more };
  (men.length > 1 ? lines : [pick(lines)]).forEach((say, i) => { if (say && men[i]) remark(men[i][0], say, 0.2 + i * 1.7); });
};
const windward = b => ({ x: b.x - 200, y: b.y + 30 });   // a blizzard comes from the left
const weather = was => {
  const [first, second] = shuffled(T.weather[fall]), sky = up();
  if (fall === 2) return stir('gale', 5.4, [first, second], { t: -0.4, dir: -1, lean: -0.2, look: windward });
  if (was === 2 && !showing()) for (const c of snowmen()) {   // shake the snow off
    const head = c.at(-1); puff(head.x, head.y - head.r * 0.9, 12, 110);
    if (!calm && c[0].ground && !c[0].trip && !c[0].work) c[0].hop = 1;
  }
  stir('gaze', 3.6, was === 2 ? [pick(T.calmer), first] : [first], { look: () => sky });
};
let spin = { x: 0, y: 0, a: null, sum: 0, at: 0 }, dizzied = -99, tilted = -99;
const whirl = () => {        // fast circles with the pointer make everybody dizzy who watches it, or the one who is in the hand
  const dx = mouse.x - spin.x, dy = mouse.y - spin.y, a = Math.atan2(dy, dx), by = spin.a === null ? 0 : Math.atan2(Math.sin(a - spin.a), Math.cos(a - spin.a));
  if (Math.hypot(dx, dy) < 8) return;
  spin = { x: mouse.x, y: mouse.y, a, at: time, sum: Math.abs(by) > 2 ? 0 : spin.sum * Math.exp((spin.at - time) / 2) + by };   // to and fro is not a circle
  if (Math.abs(spin.sum) < 2 * TAU || time - dizzied < 14) return;
  spin.sum = 0; dizzied = time;
  if (held?.kid && chain(held).at(-1).look) remark(held, pick(T.dizzy), 0, 'dizzy', chain(held).at(-1)).over = true;
  else stir('dizzy', 3.8, shuffled(T.dizzy).slice(0, 2), { look: b => b });
};
// The stars are little bells: each has its own note, higher from left to right, so that a tune can be played. The moon is a big one.
const TONES = ['C5', 'D5', 'E5', 'F5', 'G5', 'A5', 'B5', 'C6', 'D6', 'E6', 'F6', 'G6'];
let strum = null, melody = { n: 0, at: -9 }, rang = -99, moonlit = 0;   // the finger that plays; how many notes in a row; when somebody last said something about it; how brightly the moon shines
const starAt = (x, y) => {
  const m = moonAt(), far = s => Math.hypot(s.x - x, s.y - y), s = stars.filter(s => !s.off && s.lit > 0.5).sort((a, b) => far(a) - far(b))[0];
  return s && far(s) < (mouse.touch ? 30 : 18) ? s : far(m) < m.size * 0.5 ? 'moon' : null;
};
const ring = s => {
  const big = s === 'moon', o = big ? moonAt() : s, n = stars.filter(s => !s.off).sort((a, b) => a.x - b.x).indexOf(s);
  chimed(() => { if (big) { bell(pitch('G3'), 0.2); bell(pitch('D4'), 0.1, 0.03); } else bell(pitch(TONES[n]), 0.11); });
  if (big) moonlit = 1; else s.hot = 1.3;
  hum.push({ x: o.x + 10, y: o.y - 12, t: 0, p: rnd(0, TAU), two: big });
  for (let i = 0; i < 7; i++) { const a = rnd(0, TAU), v = calm ? 0 : rnd(30, 80), at = calm ? 14 : 5; sparks.push({ x: o.x + Math.cos(a) * at, y: o.y + Math.sin(a) * at, vx: Math.cos(a) * v, vy: Math.sin(a) * v, t: 0, len: rnd(0.7, 1.1), r: rnd(0.9, 1.6), color: '#ffe7a0' }); }
  melody = { n: time - melody.at < 2.5 ? melody.n + 1 : 1, at: time };
  if (showing()) return;
  const who = nearest(o);
  notice = { o, t: 1.4 }; breath = Math.max(breath, 3);   // they listen
  if (who && time - rang > 50 && !talking() && !remarks.some(r => r.say)) { rang = time; remark(who, pick(big ? T.sky.moon : T.sky.star), 0.4, 'talk', o); }
};
const introduce = (head, lines) => {   // the first words of a new snowman, and the nearest one answers
  lastBorn = time;
  const say = word(lines, head), name = called(head)?.[0], near = nearest(head), begun = chain(head).length === 2;
  for (const p of running()) if (!p.on.close) { p.on = null; p.wait = rnd(3, 6); }   // the others stop talking and listen
  thread = promise = null; stopPoem(); if (scene?.kind !== 'midnight') stopScene(); remarks = []; remark(head, say);
  if (!near) return;
  const named = !!name && say.includes(name) && Math.random() < 0.7, wait = 1.6 + say.length * 0.04;
  if (begun && Math.random() < 0.6) { noticed = time; remark(near, word(T.child.second, near), wait); }   // tells the player what is still missing
  else remark(near, word(T.welcome.filter(t => t.includes('{') === named), near, head), wait);
  met.set(pals([chain(near), chain(head)]), time);
};

const up = () => pick([moonAt(), ...stars.filter(s => !s.off)]);   // something to look at in the sky
const reaction = (c, me, more) => {        // how the other one takes a joke; more: they are not done yet, so nobody laughs out loud every time
  const own = T.kinds[kind(me)] ?? {}, r = Math.random(), q = Math.random(), [loud, soft, slow] = more ? [0.25, 0.68, 0.74] : [0.48, 0.7, 0.82];
  if (!c.ha && !c.oh) return [];
  if (own.joke && r < 0.6) return [[pick(own.joke), 'hips'], ...(Math.random() < 0.55 ? [[pick(own.caved), 'laugh', 0.9]] : [])];
  if (c.oh) return [[r < 0.6 ? pick(T.groan) : '', 'groan']];   // can't believe how bad it was
  if (own.lost && r < 0.2) return [[pick(own.lost), 'talk']];
  return q < loud ? [[pick(T.laugh), 'laugh']] : q < soft ? [['', 'giggle']] : q < slow ? [[pick(T.late), 'laugh', 1.6]] : [[pick(own.nod ?? T.nod), 'talk']];
};
const STARTS = { joker: 2, grumbler: 0.6 };   // who likes to begin
const newChat = (pair, gap, men) => {
  const ready = { hug: cuddle(pair, gap), fight: !calm && play < PLAY[0] - 90 && backOff(pair[0][0], pair[1][0]) !== false };   // what a chat may lead to
  const can = [0, 1].flatMap(first => T.jokes.filter(c => (!c.if || MOMENTS[c.if](pair[first], pair[1 - first])) && (!c.talk || (speaks(c.talk[0], pair[first][0], pair[1 - first][0]) && speaks(c.talk[1], pair[1 - first][0], pair[first][0]))) && (!c.then || ready[c.then])).map(c => ({ c, first })));
  const fresh = can.filter(f => !recent.includes(f.c.id)), all = fresh.length ? fresh : can;   // nothing new left to tell: the old ones again
  const some = test => { const list = all.filter(test); return list.length ? list : null; };
  const lead = pair.findIndex(c => c[0] === promise?.root), on = thread?.on, same = on && some(f => f.c.on === on);
  const news = some(f => JUST.includes(f.c.if)), home = some(f => f.c.talk), now = some(f => f.c.if), other = some(f => f.c.on !== on && !stale.includes(f.c.on));
  const from = lead >= 0 && some(f => f.first === lead && f.c.ha && !f.c.if) || same || [[news, 0.7], [home, 0.4], [now, 0.35]].find(([list, k]) => list && Math.random() < k)?.[0] || other || all;
  const { c, first } = pickBy(from, f => STARTS[kind(pair[f.first][0])] ?? 1);
  recent = [...recent, c.id].slice(-Math.floor(T.jokes.length * 0.5)); promise = null;
  if (thread) thread.left--; else thread = { pals: pals(pair), roots: pair.map(c => c[0]), left: pick([1, 1, 2]), idle: 0 };
  if (c.on !== on) stale = [...stale, thread.on = c.on].slice(-3);
  if (c.then) thread.left = 0;

  const say = [...(c.ha ?? c.oh ?? c.say)], lines = [], mid = (pair[0][0].x + pair[1][0].x) / 2, far = m => Math.abs(m[0].x - mid);
  const third = men.filter(m => !pair.includes(m) && !m[0].act && !m[0].trip && !m[0].work && far(m) < Math.max(300, W * 0.3)).sort((a, b) => far(a) - far(b))[0];
  let at = 0;
  const put = (text, who, how = null, gap = 0.25, len = text ? 1.6 + text.length * 0.05 : 1.5) => { if (lines.length) at += gap; lines.push({ say: text, at, len, who, how, look: how === 'gaze' ? up() : null }); at += len; };
  if (same && c.q) say[0] = c.q;
  else if (on && (!same || Math.random() < 0.25)) put(pick(T.links), first);   // to change the subject, or just to go on
  say.forEach((text, i) => {               // a breath between the lines, and a longer one before the punchline
    const who = i % 2 ? 1 - first : first;
    put(fill(text, pair[who][0], pair[1 - who][0]), who, c.do?.[i] || null, !c.say && i === say.length - 1 ? 0.65 : 0.25);
  });
  const me = 1 - lines.at(-1).who, them = pair[me][0];
  if (c.then) { const own = T.kinds[kind(them)]?.[c.then]; if (own) put(pick(own), me); }
  else if (c.third && third && Math.random() < 0.75) { put(c.third, 2, null, 0.15); if (!c.say) put('', me, 'giggle', 0.1); }   // somebody was listening and has something to add
  else {
    const end = reaction(c, them, thread.left > 0);
    for (const [text, how, gap = 0.1] of end) put(text, me, how, gap);
    if (third && end.at(-1)?.[1] === 'laugh' && Math.random() < 0.2) put(pick(T.chime), 2, 'laugh', 0.1);
  }
  return { lines, len: at, third: third?.[0], then: c.then, from: pair[first][0] };
};
const askHug = (pair, how) => {            // a hug needs a word first; the big one asks if it is going to pick up the little one
  const first = how === 'lift' ? +(tall(pair[1]) > tall(pair[0])) : pick([0, 1]), [a, b] = [pair[first][0], pair[1 - first][0]], text = word(T.cuddle, a, b), own = T.kinds[kind(b)]?.hug;
  const lines = [{ say: text, at: 0, len: 1.5 + text.length * 0.04, who: first }];
  if (own) lines.push({ say: pick(own), at: lines[0].len + 0.2, len: 2.3, who: 1 - first });
  cozy = rnd(...COZY); thread = { pals: pals(pair), roots: pair.map(c => c[0]), left: 0, idle: 0 };
  return { lines, len: lines.at(-1).at + lines.at(-1).len, then: 'hug' };
};
const chatAct = (on, me, dir, other) => {  // me: 0 and 1 are the two who talk, 2 is somebody next to them
  const l = on.lines.find(l => on.t < l.at + l.len) ?? on.lines.at(-1), mine = l.who === me, t = on.t - l.at, react = l.how && t > 0 && (mine || (me < 2 && /laugh|giggle/.test(l.how)));
  return { me, t: react ? t : on.t, dir, other, e: react ? smooth(Math.min(t, l.len - t) / 0.25) : smooth(Math.min(on.t, on.len - on.t) / 0.3), kind: react ? l.how : mine ? 'talk' : 'listen',
    look: react ? l.look : null, say: mine && t > 0 ? l.say : null, sayE: smooth(Math.min(t, l.len - t) / 0.2) };
};
const SNEEZE = 0.95;       // the moment it bursts out
const leaning = (act, b) => {              // how far a ball is off its place, from what the snowman is doing
  if (act.kind === 'laugh' || act.kind === 'giggle') return shake(b) * act.e * (act.kind === 'laugh' ? 1 : 0.5);
  if (act.kind === 'cold') return calm ? 0 : Math.sin(time * 24) * b.r * 0.014 * act.e;
  if (act.kind === 'sneeze') return calm ? 0 : act.dir * b.r * (act.t < SNEEZE ? -0.14 * smooth(act.t / SNEEZE) : 0.24 * smooth((act.t - SNEEZE) / 0.08) * smooth((SNEEZE + 0.7 - act.t) / 0.5) - 0.14 * smooth((SNEEZE + 0.08 - act.t) / 0.08));
  return act.dir * b.r * ({ whisper: 0.15, ear: 0.13, freeze: 0, seek: 0, shut: 0 }[act.kind] ?? 0.08) * act.e;
};
const sneezing = (act, head, dt) => { if (act.kind === 'sneeze' && act.t >= SNEEZE && act.t - dt < SNEEZE) puff(head.x + act.dir * head.r, head.y + head.r * 0.1, 14, 110); };

// ---- Throwing snow --------------------------------------------------------
// Sometimes one snowman throws a little snowball at another. And one hit by the player may answer, right into the screen.
let pitching = null, grudge = null, shots = [], splats = [], toss = rnd(20, 40), lastShot = -99, lastGlass = -99;
const PITCH = [[0, 0.7, 0.1], [0.45, 0.75, 1.05], [0.9, 0.42, -1.15], [1.02, 1.15, -0.4], [1.5, 1, 0.1]];   // time, then where the hand is, in body radii
const THROWS = { joker: 2.5, grumbler: 0.6 };   // who likes to throw
const aim = (men, from = null, to = null) => {   // who throws at whom: some way apart, with room for the ball above everybody between them
  const able = men.filter(c => !c[0].act && !c[0].work && !c[0].trip && !c[0].aloft && c[0].ground), options = [];
  for (const a of able) for (const b of able) {
    const far = Math.abs(a[0].x - b[0].x);
    if (a === b || (from && (a[0] !== from || b[0] !== to)) || far < (a[0].r + b[0].r) + 45 || far > 900) continue;
    const between = men.filter(c => (c[0].x - a[0].x) * (b[0].x - c[0].x) > 0), peak = Math.min(a.at(-1).y, b.at(-2).y, ...between.map(c => c.at(-1).y - c.at(-1).r * 2)) - 30;
    if (peak > 20) options.push({ man: a[0], target: b[0], peak });
  }
  if (!options.length) return null;
  const o = pickBy(options, o => THROWS[kind(o.man)] ?? 1), dir = Math.sign(o.target.x - o.man.x), short = o.target.x - dir * (o.target.r + rnd(14, 30));
  return { ...o, dir, t: 0, miss: Math.random() < 0.25 && Math.abs(short - o.man.x) > o.man.r + 40 ? short : null, say: Math.random() < 0.5 ? word(T.pitch, o.man, o.target) : null };
};
const pane = men => {       // a free spot on the "glass": below the title, above the snowmen and their words
  const s = stage.getBoundingClientRect(), q = clamp(W * 0.15, 54, 84), text = [...document.querySelectorAll('header > *')].map(e => e.getBoundingClientRect());
  const spots = [0.5, 0.4, 0.6, 0.3, 0.7, 0.2, 0.8].map(k => {
    const x = W * k, hi = Math.max(8, ...text.filter(r => x + q > r.left - s.left && x - q < r.right - s.left).map(r => r.bottom - s.top + 8));
    const lo = Math.min(top - 40, ...men.filter(c => Math.abs(c[0].x - x) < q + 90).map(c => c.at(-1).y - c.at(-1).r * 2.3 - 40));
    return { x, hi, room: lo - hi };
  });
  const best = spots.find(p => p.room > q * 2.8) ?? spots.sort((a, b) => b.room - a.room)[0], r = clamp(best.room / 2.8, 22, q);
  return { x: best.x, y: best.hi + r * 1.05, r };
};
const splat = ({ x, y, r }) => {
  const edge = Array.from({ length: 26 }, (_, i) => { const a = (i + rnd(-0.25, 0.25)) / 26 * TAU, d = i % 2 ? rnd(0.7, 1) : rnd(0.48, 0.6); return [Math.cos(a) * d, Math.sin(a) * d]; });
  const drops = Array.from({ length: 12 }, () => { const a = rnd(0, TAU), d = rnd(1, 1.35); return [Math.cos(a) * d, Math.sin(a) * d, rnd(0.03, 0.08)]; });
  splats.push({ x, y, r, t: 0, edge, drops, drips: [-0.34, -0.02, 0.3].map(k => [k + rnd(-0.07, 0.07), rnd(0.3, 0.75), rnd(0.05, 0.08)]) });
};
const quit = () => {         // no more throwing; a ball in the air falls apart
  for (const s of shots) puff(s.x, s.y, 8, 60);
  pitching = grudge = null; shots = [];
};
const pitchSnow = (dt, men, free) => {
  for (const s of splats) s.t += dt;
  splats = splats.filter(s => s.t < 2.6);
  if (scare || carol || poem || project || held?.kid) quit();
  const here = b => men.find(c => c[0] === b);
  if (grudge && (grudge.t += dt) > 1.7) {
    const c = here(grudge.man);
    if (!c || grudge.t > 6) grudge = null;
    else if (!pitching && c[0].ground && !c[0].trip && !c[0].aloft && c[0] !== held && !remarks.some(r => r.head === c.at(-1)) && (!c[0].act || c[0].act.kind !== 'bye')) {
      for (const p of running()) if (p.on.roots.includes(c[0])) { p.on = null; p.wait = 4; }
      const to = pane(men); lastGlass = time; grudge = null;
      pitching = { man: c[0], glass: to, dir: Math.sign(to.x - c[0].x) || 1, t: 0, say: word(T.pitch, c[0]) };
    }
  }
  if (free && !calm && !held && !pitching && !grudge && !shots.length && men.length > 1 && (toss -= dt) < 0) { pitching = aim(men); toss = pitching ? rnd(50, 100) : 5; }
  if (pitching) {
    const p = pitching, c = here(p.man), before = p.t;
    if (!c || p.man === held || p.man.act || p.man.trip || !p.man.ground || (p.target && !here(p.target))) pitching = null;
    else {
      p.t += dt;
      const i = Math.max(1, PITCH.findIndex(k => k[0] > p.t)), a = PITCH[i - 1], b = PITCH[i] ?? a, u = smooth((p.t - a[0]) / (b[0] - a[0] || 1)), body = c.at(-2);
      const arm = [a[1] + (b[1] - a[1]) * u, a[2] + (b[2] - a[2]) * u], out = 1.02;
      if (before < 0.45 && p.t >= 0.45) puff(p.man.x + p.dir * p.man.r, surf(p.man.x + p.dir * p.man.r), 5, 50);   // scoops up some snow
      if (before < out && p.t >= out) {
        const from = { x: body.x + p.dir * body.r * 1.6, y: body.y - body.r * 0.7 }, r = clamp(body.r * 0.28, 5, 9), aimed = p.target && chain(p.target).at(-2);
        if (p.glass && calm) { splat(p.glass); remark(p.man, pick(T.glass), 0.6); }
        else shots.push({ ...from, from, r, t: 0, dir: p.dir, duel: p.duel, man: p.man, glass: p.glass, target: p.target, miss: p.miss, peak: p.peak, a: 0, seed: rnd(0, 100), size: r, dur: p.glass ? 0.75 : 0.5 + Math.abs((aimed ?? from).x - from.x) / 900 });
      }
      p.man.act = { kind: 'throw', t: p.t, dir: p.dir, e: smooth(Math.min(p.t, 1.6 - p.t) / 0.2), arm, ball: p.t > 0.45 && p.t < out && clamp(body.r * 0.28, 5, 9),
        look: p.look ?? p.glass ?? chain(p.target).at(-1), say: p.say, sayE: smooth(Math.min(p.t, 1.5 - p.t) / 0.2) };
      const back = p.t < 0.45 ? 0.5 : p.t < 0.95 ? -1 : 1;
      for (const b of c) if (b.on) b.lean = calm ? 0 : p.dir * back * b.r * 0.1 * p.man.act.e;
      if (p.t > 1.6) pitching = null;
    }
  }
  for (const s of shots) {
    s.t += dt; s.a += dt * 6;
    const u = Math.min(1, s.t / s.dur);
    if (s.glass) {           // straight at the viewer, bigger and bigger
      const k = u * u;
      s.x = s.from.x + (s.glass.x - s.from.x) * u; s.y = s.from.y + (s.glass.y - s.from.y) * u - 40 * u * (1 - u); s.r = s.size + (s.glass.r * 0.8 - s.size) * k;
      if (u === 1) { splat(s.glass); puff(s.x, s.y, 20, 220); if (here(s.man)) remark(s.man, pick(T.glass), 0.5); }
    } else {
      const c = here(s.target), at = s.miss !== null ? { x: s.miss, y: surf(s.miss) } : c?.at(-2);
      if (!at) { puff(s.x, s.y, 8, 60); s.done = true; continue; }
      const goal = { x: at.x - (s.miss === null ? s.dir * at.r * 0.8 : 0), y: at.y }, bend = 2 * (Math.min(s.peak, s.from.y - 30) - (s.from.y + goal.y) / 2);
      s.x = s.from.x + (goal.x - s.from.x) * u; s.y = s.from.y + (goal.y - s.from.y) * u + bend * 2 * u * (1 - u);
      if (u === 1) {
        puff(s.x, s.y, 16, 130); lastShot = time;
        if (s.miss !== null) deposit(s.x, 40, 12); else { at.vx += s.dir * 130; c.at(-1).vx += s.dir * 60; }
        const man = here(s.man);
        if (s.duel) { if (scene) scene.landed = { hit: s.miss === null }; }   // a snowball fight has its own words
        else if (s.miss !== null) { if (man) remark(s.man, pick(T.missed)); remark(s.target, pick(T.dodged), 2); }
        else if (man && !scene && play < PLAY[0] - 60 && Math.random() < 0.4 && Math.abs(men.indexOf(man) - men.indexOf(c)) === 1) scene = startScene(men, 'fight', { who: [s.man, s.target], from: 1, call: false });   // won't take it!
        else { remark(s.target, phrase(s.target, 'hits', s.man)); if (man) remark(s.man, word(T.sorry, s.man, s.target), 2); }
      }
    }
    if (u === 1) s.done = true;
    notice = { o: s, t: 0.5 };   // everybody follows it with their eyes
  }
  shots = shots.filter(s => !s.done);
};

// Now and then somebody hops over to another place, preferably next to a friend.
const leap = (c, men, beside = true) => {   // sets off for a free spot, next to somebody if they are all apart; says whether it is right over somebody
  const b = c[0], others = balls.filter(o => !o.on && o !== b), from = b.x;
  const free = x => x > L + b.r + 14 && x < R - b.r - 14 && Math.abs(x - from) > Math.min(110, (R - L) * 0.2) && (beside || Math.abs(x - from) < 420) && others.every(o => Math.abs((o.trip?.to ?? o.spot?.x ?? o.x) - x) > o.r + b.r + 6);
  const close = beside ? men.filter(m => m[0] !== b).flatMap(m => [-1, 1].map(s => m[0].spot.x + s * (m[0].r + b.r) * rnd(1.12, 1.4))).filter(free) : [];
  const anywhere = Array.from({ length: 12 }, () => beside ? rnd(L, R) : from + rnd(-420, 420)).filter(free);
  const spots = close.length && (Math.random() < 0.65 || !pairs.size || !anywhere.length) ? close : anywhere;
  if (!spots.length) return null;
  const to = pick(spots), between = others.filter(o => o.x > Math.min(from, to) - b.r - o.r && o.x < Math.max(from, to) + b.r + o.r);
  const inWay = between.filter(o => (o.x - from) * (to - o.x) > 0);
  const over = inWay.length > 0, high = over ? Math.max(...inWay.map(o => tall(chain(o)) + o.r)) + 40 : 0;
  if (over && high + tall(c) > top) return null;           // no room above to leap over them
  const n = over ? 1 : Math.max(1, Math.round(Math.abs(to - from) / 75));
  b.trip = { from, to, n, i: 0, t: 0, high: over ? high : 30, dur: over ? 0.55 + high / 480 : 0.36, air: 0 };
  return over ? 'over' : 'hop';
};
const travel = men => {
  const able = men.filter(c => !c[0].act && !c[0].work && c[0].ground && !c[0].aloft && time > c[0].stay && c[0].spot.x > L && c[0].spot.x < R && !thread?.roots.includes(c[0]) && promise?.root !== c[0]);
  if (!able.length) return false;
  const c = pick(able), how = leap(c, men);
  if (!how) return false;
  c[0].trip.visit = true;
  if (!talking() && !remarks.length && quiet > 1.5 && Math.random() < (how === 'over' ? 0.6 : 0.2)) remark(c[0], pick(how === 'over' ? T.leap : T.stroll));
  return true;
};
const ride = (b, dt) => {    // one physics step of a trip: crouch, fly in an arc, land
  const p = b.trip, crouch = p.n > 1 ? 0.12 : 0.45, ox = b.x, oy = b.y;
  p.t += dt;
  const u = clamp((p.t - crouch) / p.dur, 0, 1), xa = p.from + (p.to - p.from) * p.i / p.n, xb = p.from + (p.to - p.from) * (p.i + 1) / p.n;
  b.x = xa + (xb - xa) * u;
  b.y = (restY(xa, b.r) - (p.i ? 0 : p.up ?? 0)) * (1 - u) + restY(xb, b.r) * u - 4 * p.high * u * (1 - u) + (u ? 0 : Math.min(4, p.t / crouch * 4));   // up: it may start from above the snow
  b.vx = (b.x - ox) / dt; b.vy = (b.y - oy) / dt; b.a += (b.x - ox) / b.r * 0.1; b.ground = false;
  p.air = Math.sin(u * Math.PI);
  if (u < 1) return;
  puff(b.x, b.y + b.r * 0.9, p.n > 1 ? 5 : 20, p.n > 1 ? 60 : 130);
  b.vx = b.vy = 0; p.t = 0;
  if (++p.i === p.n) { b.trip = null; b.stay = time + 12; if (p.visit) b.came = time; }
};

// Somebody dropped in between two others hangs there and never reaches the snow. After a moment he hops out to a free place, or they make room for him.
const unstick = (dt, men) => {
  for (const c of men) {
    const b = c[0], caught = !b.ground && b !== held && !b.aloft && !b.trip && !b.work && b.x > L && b.x < R && Math.hypot(b.vx, b.vy) < 90;
    b.stuck = caught ? b.stuck + dt : 0;
    if (b.stuck < 0.5) continue;
    b.flying = false;
    const up = restY(b.x, b.r) - b.y;
    if (leap(c, men)) { b.trip.up = up; remark(b, pick(T.leap)); continue; }
    const row = balls.filter(o => !o.on && o !== b && o.ground).sort((p, q) => p.x - q.x), wide = list => list.reduce((sum, o) => sum + 2 * o.r, 0);
    row.forEach((o, i) => {
      const x = o.x + Math.sign(o.x - b.x) * 60 * dt;
      if (Math.abs(o.x - b.x) < o.r + b.r && x > L + wide(row.slice(0, i)) + o.r + 14 && x < R - wide(row.slice(i + 1)) - o.r - 14) o.x = x;   // but nobody is pushed off the ledge
    });
  }
};

// A snowman left alone for long rolls three balls and builds itself a neighbour. Sometimes it has just wished for one on a shooting star.
let wished = false;
const touching = (a, b) => 2 * Math.sqrt(a * b);   // distance between two touching balls of these sizes, both on the ground
const plan = (man, only = false) => {   // is there a side with enough room? returns what to build and where; only: just asking
  const root = man[0], size = clamp(root.r * rnd(0.8, 1.1), 15, maxR()), sizes = [size, size * 0.75, size * 0.56];
  const least = touching(size, sizes[1]) + touching(sizes[1], root.r) + 45;
  const room = side => Math.min((side < 0 ? root.x - L : R - root.x) - size - 14,
    ...balls.filter(o => !o.on && o !== root && (o.x - root.x) * side > 0).map(o => Math.abs(o.x - root.x) - touching(o.r, size) - 8));
  const side = room(-1) > room(1) ? -1 : 1;
  if (room(side) < least || balls.length + 3 > MAX_BALLS) return null;
  if (only) return true;
  root.work = true;
  return { man: root, side, sizes, home: root.x, spot: root.x + side * Math.min(room(side), rnd(least, least + 120)),
    phase: wished ? 'back' : 'bored', t: 0, parts: [], ball: null, last: null, from: 0, pace: 0, e: 0, up: 0 };
};
const abandon = () => {      // somebody got in the way: leave everything as it is
  if (!project) return;
  project.man.work = false; project.man.vx = 0;
  if (project.ball) project.ball.work = false;
  project = null; alone = rnd(20, 40);
};
const build = dt => {        // one physics step of the work
  const p = project, { man, side, parts } = p, i = parts.length, crew = chain(man), mine = [...parts, ...(p.ball ? [p.ball] : [])];
  const inWay = o => !o.on && o.ground && o !== man && o !== held && !mine.includes(o) && (o.x - man.x) * side > 0 && (o.x - p.spot) * side < 0;
  if (!balls.includes(man) || man === held || !man.kid || !crew.at(-1).look || p.ball?.kid || crew.includes(held) || mine.includes(held)
    || mine.some(b => !balls.includes(b)) || parts.some((b, n) => n && b.on !== parts[n - 1]) || balls.some(inWay)) return abandon();
  if (i) p.spot = parts[0].x;
  p.t += dt;
  const go = phase => { p.phase = phase; p.t = 0; };
  const walk = (to, speed) => {
    const ox = man.x, oy = man.y;
    man.x += clamp(to - man.x, -speed * dt, speed * dt); p.pace += Math.abs(man.x - ox);
    man.y = restY(man.x, man.r) - (calm ? 0 : Math.abs(Math.sin(p.pace / 14)) * 5);
    man.vx = (man.x - ox) / dt; man.vy = (man.y - oy) / dt; man.ground = true;
    return Math.abs(to - man.x) < 0.5;
  };
  if (p.phase === 'bored') {
    walk(man.x, 0);
    if (p.t > 2.4) go('back');
  } else if (p.phase === 'back') {   // return for the next ball
    if (!walk(p.home, 150) || p.t < 0.3) return;
    const b = p.ball = p.last = makeBall(man.x + side * touching(6, man.r), 0, 6);
    b.work = true; b.y = restY(b.x, b.r); balls.push(b); p.from = b.x; puff(b.x, surf(b.x), 5, 50);
    remark(man, T.making[i]); go('roll');
  } else if (p.phase === 'roll') {
    const b = p.ball, goal = i ? p.spot - side * touching(parts[0].r, p.sizes[i]) : p.spot, ox = b.x;
    b.x += side * Math.min(95 * dt, Math.abs(goal - b.x));
    gather(b, b.x - ox);
    b.r = 6 + (p.sizes[i] - 6) * Math.min(1, Math.abs(b.x - p.from) / Math.abs(goal - p.from)) ** 0.7;
    b.y = restY(b.x, b.r); b.a += (b.x - ox) / b.r;
    walk(b.x - side * touching(b.r, man.r), 190);
    if (Math.abs(goal - b.x) > 0.01) return;
    b.x = goal;
    if (i) { p.from = b.x; p.low = b.y; go('lift'); }
    else { b.work = false; b.ground = true; b.stay = time + 25; parts.push(b); p.ball = null; go('back'); }
  } else if (p.phase === 'lift') {   // up onto the stack
    const b = p.ball, on = parts.at(-1), u = smooth(p.t / 0.6);
    b.x = p.from + (on.x - p.from) * u; b.y = p.low + (slotY(on, b) - p.low) * u - 70 * u * (1 - u);
    walk(man.x, 0);
    if (p.t < 0.6) return;
    b.work = false; p.ball = null; parts.push(b); attach(b, on);
    if (parts.length === 3) remark(b, pick(T.made));
    go(parts.length < 3 ? 'back' : 'done');
  } else {                          // look, a friend!
    walk(man.x, 0);
    if (p.t < 2.2) return;
    remark(man, pick(T.together)); met.set(pals([crew, chain(parts[0])]), time);
    man.work = false; man.vx = 0; man.stay = parts[0].stay = time + 15; project = null; alone = rnd(...LONELY);
  }
};

// ---- Singing carols -------------------------------------------------------
// When nobody has touched the game for a while, one snowman calls the others to sing. They agree, come together,
// take stars from the sky, dress up and sing. If there are many of them, some stay to listen, then clap and say thanks.
const WEAR = ['red', 'blue', 'tall', 'kuchma'];   // winter wear: two flowered shawls (khustky), a shawl over a tall hat, and a lambskin hat
let carol = null, lull = rnd(...LULL), lastCarol = -99, turn = 0;   // turn: how many songs they have sung, they take turns
const between = (t, from, to, soft = 0.25) => smooth(Math.min(t - from, to - t) / soft);   // 0 outside, 1 inside
const shuffled = list => list.map(v => [Math.random(), v]).sort((a, b) => a[0] - b[0]).map(v => v[1]);

const meeting = (group, men) => {   // places side by side, as near as possible to where they stand now
  const roots = group.map(c => c[0]), at = [0];
  for (let i = 1; i < roots.length; i++) at.push(at[i - 1] + (roots[i - 1].r + roots[i].r) * 1.22 + 8);
  const width = at.at(-1), others = balls.filter(o => !o.on && !roots.includes(o)), rest = men.filter(c => !group.includes(c)).map(c => c[0]);
  const middle = roots.reduce((sum, b) => sum + b.x, 0) / roots.length - width / 2, starts = [];
  for (let x = L + roots[0].r + 16; x <= R - roots.at(-1).r - 16 - width; x += 6) starts.push(x);
  const free = x => roots.every((b, i) => others.every(o => Math.abs(o.x - x - at[i]) > o.r + b.r + 6) && rest.every(o => (o.x - b.x) * (o.x - x - at[i]) > 0));
  const x = starts.sort((a, b) => Math.abs(a - middle) - Math.abs(b - middle)).find(free);
  return roots.map((b, i) => x === undefined ? b.x : x + at[i]);   // no room to meet: everyone sings from their own place
};
const walk = (b, to) => {                   // a trip in small hops, over any snowball lying in the way
  const n = clamp(Math.round(Math.abs(to - b.x) / 75), 1, 8), inWay = balls.filter(o => loose(o) && (o.x - b.x) * (to - o.x) > 0);
  return { from: b.x, to, n, i: 0, t: 0, high: calm ? 0 : Math.max(30, ...inWay.map(o => o.r * 2 + 14)), dur: 0.36, air: 0 };
};
const startCarol = men => {
  const words = T.songs[turn++ % T.songs.length], tune = SONGS[words.name];
  const n = men.length, count = n < 4 ? n : Math.min(4, Math.ceil(n / 2)), from = Math.floor(rnd(0, n - count + 1));
  const group = men.slice(from, from + count), wear = [pick(WEAR.slice(0, 3))];
  wear.push(...shuffled(WEAR.filter(w => w !== wear[0])));   // whoever calls always gets a shawl
  const places = meeting(group, men), hops = Math.max(0, ...group.map((c, i) => Math.abs(places[i] - c[0].x) > 6 ? walk(c[0], places[i]).n : 0));
  const go = 1.9 + 0.5 * (count - 1) + 1.2, sky = go + (hops ? 0.4 + Math.max(0.81, hops * 0.48) : 0.4);
  const sing = sky + 0.35 * (count - 1) + 2.4, end = sing + (tune.bars + tune.tail) * tune.bar, yes = shuffled(T.carolYes), free = stars.filter(s => !s.off || stars.filter(o => !o.off).length < 4);
  const singers = shuffled(group).map((c, i) => {
    const at = group.indexOf(c), to = places[at], star = free.sort((a, b) => Math.abs(a.x - to) - Math.abs(b.x - to)).shift();
    return { root: c[0], side: at < (count - 1) / 2 ? -1 : 1, wear: wear[i], at: sky + 0.35 * i, to: Math.abs(to - c[0].x) > 6 ? to : null, from: star };
  });
  const crowd = men.filter(c => !group.includes(c)).map(c => c[0]), thanks = shuffled([...T.carolThanks, ...words.thanks]), says = [];
  const say = (who, text, at, len = 1.9) => says.push({ who, text, at, len });
  say(singers[0].root, pick(words.call), 0.2);
  singers.slice(1).forEach((s, i) => say(s.root, T.kinds[kind(s.root)]?.carolYes ? phrase(s.root, 'carolYes') : yes[i], 1.9 + 0.5 * i));
  if (hops) say(singers[0].root, pick(T.carolCloser), go - 0.9, 1.9);
  if (crowd.length) say(pick(crowd), pick(T.carolHush), sing - 1.9, 1.8);
  const long = tune.each * tune.bar;           // a line of words takes this long
  words.lines.forEach((text, i) => says.push({ line: i, text: '♪ ' + text, at: sing + i * long, len: long }));
  crowd.slice(0, 3).forEach((c, i) => say(c, thanks[i], end + 0.3 + 0.6 * i, 2.1));
  if (crowd.length) say(singers[0].root, pick(T.carolBow), end + 2.2, 2);
  else say(singers[0].root, pick(T.carolEnd), end + 0.4, 2);
  return { t: 0, tune, singers, crowd, says, go, sky, sing, end, home: end + (crowd.length ? 4 : 2.4), beat: 0, hearts: false };
};
const stopCarol = () => {
  if (!carol) return;
  hush(); lastCarol = time; lull = rnd(...ENCORE); muse = T.sad && turn - wept >= SORROW ? rnd(30, 55) : Math.max(muse, 40); play = Math.max(play, 25); breath = rnd(1.5, 4); carol = null;   // the sad poem does not keep them waiting
};
const perform = (dt, men) => {
  const k = carol, { bar: BAR, bars: BARS, join, each, beats } = k.tune, t = k.t += dt, on = t - k.sing, singing = on > 0 && t < k.end, here = b => men.some(c => c[0] === b);
  for (const s of k.singers) if (!here(s.root)) puff(s.root.x, s.root.y - s.root.r * 2, 14, 120);   // taken away: the outfit is gone
  k.singers = k.singers.filter(s => here(s.root)); k.crowd = k.crowd.filter(here);
  for (const [root] of men) if (!k.crowd.includes(root) && !k.singers.some(s => s.root === root)) k.crowd.push(root);   // whoever is not singing listens
  if (k.singers.length < 2 || t > k.home + 1.6) return stopCarol();
  if (on > -0.3 && t < k.end) singNotes(k.tune, on); else if (t >= k.end) lastCarol = time;
  const words = root => {
    const l = k.says.find(l => t >= l.at && t < l.at + l.len && (l.who ?? k.singers[l.line * each < join ? 0 : l.line % k.singers.length].root) === root);
    return l ? { say: l.text, sayE: smooth(Math.min(t - l.at, l.at + l.len - t) / 0.2), soft: singing && !sound } : { say: null, sayE: 0 };   // without the sound they sing in a whisper
  };
  const bar = Math.floor(on / BAR), part = on / BAR % 1, note = beats.findLast(n => part >= n) ?? 0;
  const sway = calm ? 0 : Math.sin(on / BAR * Math.PI);
  const lead = chain(k.singers[0].root).at(-1), middle = k.singers.reduce((sum, s) => sum + s.root.x, 0) / k.singers.length;
  k.singers.forEach((s, i) => {
    const { root } = s, head = chain(root).at(-1), said = words(root);
    if (s.to !== null && t > k.go) { root.trip = walk(root, s.to); s.to = null; }
    if (root.trip) { root.act = { kind: 'hop', t: time, dir: Math.sign(root.trip.to - root.trip.from), e: 1, up: root.trip.air, look: i ? lead : { x: middle, y: head.y }, ...said }; return; }
    const dir = Math.sign(middle - root.x) || s.side;
    const up = smooth((t - s.at + 0.2) / 0.6) * (1 - smooth((t - k.home - 0.5) / 0.5));
    if (!up) { root.act = { kind: said.say ? 'talk' : 'listen', t, dir, e: 1, look: i ? lead : k.singers[1] && chain(k.singers[1].root).at(-1), ...said }; return; }
    const mine = singing && (i === 0 || bar >= join);           // one voice starts, the others join in
    s.fly = smooth((t - s.at) / 1.2) * (1 - smooth((t - k.home) / 1.2));
    root.act = { kind: 'sing', t, dir, side: s.side, e: up, star: s, sway: singing ? sway : 0, ...said,
      dress: smooth((t - s.at - 1.4) / 0.5) * (1 - smooth((t - k.home - 0.4) / 0.5)), wear: s.wear,
      open: mine && (calm || bar >= BARS || part - note < 0.12),
      look: t < k.sing - 0.6 || t > k.home ? s.from : { x: head.x + sway * 25, y: head.y - 6 } };
    if (singing) for (const b of chain(root)) if (b.on) b.lean = sway * b.r * 0.09;
    if (mine && !calm && bar !== s.bar && (bar + i) % 2 === 0) hum.push({ x: head.x - s.side * head.r * 0.4, y: head.y - head.r * 1.5, t: 0, p: rnd(0, TAU), two: Math.random() < 0.4 });
    s.bar = bar;
  });
  k.crowd.forEach((root, i) => {
    if (root.act) return;
    const near = k.singers.reduce((a, b) => Math.abs(a.root.x - root.x) < Math.abs(b.root.x - root.x) ? a : b).root;
    const claps = between(t, k.end + 0.1 + 0.15 * i, k.end + 3.4 + 0.15 * i, 0.35), dir = Math.sign(near.x - root.x) || 1;
    root.act = { kind: claps ? 'clap' : 'listen', t, dir, e: claps || 1, other: near, look: chain(near).at(-1), ...words(root) };
    if (singing || claps) for (const b of chain(root)) if (b.on) b.lean = b.r * (sway * 0.04 * (singing ? 1 : 0) + dir * 0.08 * claps);
  });
  if (t > k.end + 0.5 && !k.hearts) {
    k.hearts = true;
    for (const root of k.crowd) { const b = chain(root).at(-1); for (let n = 0; n < 3; n++) hearts.push({ x: b.x + rnd(-14, 14), y: b.y - b.r * 1.2, s: rnd(4, 7), p: rnd(0, TAU), t: -n * 0.3 }); }
  }
};

// Each voice lists its bars: note and length in eighths. The browser sings it, there is no recording.
// eighths and bar: how many of them and how many seconds are in a bar, bars: how many are sung before the end, tail: how many more the last chord lasts,
// each: bars to a line of words, join: the bar where the others join in, beats: where in a bar the mouths open.
const RIFF = 'Bb4:2 A4:1 Bb4:1 G4:2', LOW = 'Bb3:2 A3:1 Bb3:1 G3:2', same = (n, bar) => Array(n).fill(bar);
const DECK = {      // the first line of the tune in three voices; it comes back at the end with another close
  high: ['A4:3 G4:1 F#4:2 E4:2', 'D4:2 E4:2 F#4:2 D4:2'], mid: ['F#4:3 E4:1 D4:2 C#4:2', 'A3:2 C#4:2 D4:2 A3:2'], low: ['D3:4 B2:2 A2:2', 'D3:2 A2:2 D3:4'],
};
const SONGS = {
  // By Mykola Leontovych (1877–1921) on a folk melody; this is his four-part setting, shortened.
  shchedryk: { eighths: 6, bar: 1.1, bars: 24, tail: 2, each: 2, join: 4, beats: [0, 1 / 3, 1 / 2, 2 / 3, 1], voices: [
    { pan: -0.35, gain: 1, lead: true, bars: [...same(8, RIFF), ...same(4, 'D5:2 C5:1 D5:1 Bb4:2'), 'G5:2 G5:1 G5:1 F5:1 Eb5:1', 'D5:2 D5:1 D5:1 C5:1 Bb4:1',
      'C5:2 C5:1 C5:1 D5:1 C5:1', 'G4:2 G4:1 G4:1 G4:2', ...same(2, ['D4:1 E4:1 F#4:1 G4:1 A4:1 Bb4:1', 'C5:1 D5:1 C5:2 Bb4:2']).flat(), ...same(4, RIFF), 'G4:12'] },
    { pan: 0.35, gain: 0.75, bars: [...same(4, ''), 'G4:6', 'F4:6', 'Eb4:6', 'D4:6', ...same(4, RIFF), ...same(4, 'G4:2 G4:1 G4:1 G4:2'),
      ...same(2, ['D4:6', 'E4:2 F#4:2 G4:2']).flat(), 'D4:6', 'C4:6', 'F4:6', 'Eb4:6', 'D4:12'] },
    { pan: -0.12, gain: 0.7, bars: [...same(8, ''), 'D4:6', 'E4:6', 'F4:2 Eb4:2 D4:2', 'G4:1 F4:1 Eb4:2 D4:2', 'D4:2 Eb4:1 Eb4:1 D4:1 C4:1', 'D4:2 D4:1 D4:1 D4:2',
      'Eb4:2 Eb4:1 Eb4:1 F4:1 Eb4:1', 'D4:2 D4:1 D4:1 D4:2', ...same(4, LOW), ...same(4, 'G3:6'), LOW, 'G3:6'] },
    { pan: 0.12, gain: 0.8, bars: [...same(8, ''), ...same(4, 'G3:2 G3:1 G3:1 G3:2'), ...same(4, LOW), 'D3:6', 'D3:6', 'D3:6', 'D3:4 Eb3:2', 'F3:6', 'Eb3:6', 'D3:6', 'C3:6', 'G2:12'] },
  ] },
  // «Добрий вечір тобі, пане господарю»: a Ukrainian folk carol. The lower voices are written for this game.
  dobryi: { eighths: 8, bar: 2.4, bars: 12, tail: 0.6, each: 1, join: 2, beats: [0, 1 / 4, 1 / 2, 3 / 4, 1], voices: [
    { pan: -0.35, gain: 1, lead: true, bars: same(2, ['F#4:1 F#4:1 E4:1 E4:1 A4:1 G#4:0.5 F#4:0.5 E4:2', ...same(2, ['B4:1 C#5:1 D5:1 D5:1 C#5:1 B4:1 A4:1 G#4:1', 'A4:2 B4:2 C#5:4']).flat(), 'B4:1 A4:1 G#4:2 A4:4']).flat() },
    { pan: 0.35, gain: 0.7, bars: same(2, ['C#4:2 B3:2 C#4:2 B3:2', ...same(2, ['G#4:1 A4:1 B4:1 B4:1 A4:1 G#4:1 F#4:1 F4:1', 'F#4:2 G#4:2 A4:4']).flat(), 'G#4:1 F#4:1 F4:2 F#4:4']).flat().map((bar, i) => i < 2 ? '' : bar) },
    { pan: -0.12, gain: 0.55, bars: same(2, ['A3:2 G#3:2 A3:2 G#3:2', ...same(2, ['E4:4 E4:2 C#4:2', 'C#4:2 E4:2 E4:4']).flat(), 'E4:1 C#4:1 C#4:2 C#4:4']).flat().map((bar, i) => i < 2 ? '' : bar) },
    { pan: 0.12, gain: 0.8, bars: same(2, ['F#3:2 E3:2 A2:2 E3:2', ...same(2, ['E3:2 B2:1 E3:1 A2:1 E3:1 F#3:1 C#3:1', 'F#3:2 E3:2 A2:4']).flat(), 'E3:1 F#3:1 C#3:2 F#3:4']).flat().map((bar, i) => i < 2 ? '' : bar) },
  ] },
  // «Deck the Halls»: a traditional Welsh tune, first printed in 1794. The lower voices are written for this game.
  deck: { eighths: 8, bar: 1.7, bars: 16, tail: 0.6, each: 2, join: 0, beats: [0, 1 / 4, 1 / 2, 3 / 4, 1], voices: [
    { pan: -0.35, gain: 1, lead: true, bars: [...same(2, [...DECK.high, 'E4:1 F#4:1 G4:1 E4:1 F#4:3 E4:1', 'D4:2 C#4:2 D4:4']).flat(),
      'E4:3 F#4:1 G4:2 E4:2', 'F#4:3 G4:1 A4:2 E4:2', 'F#4:1 G4:1 A4:2 B4:1 C#5:1 D5:2', 'C#5:2 B4:2 A4:4', ...DECK.high, 'B4:1 B4:1 B4:1 B4:1 A4:3 G4:1', 'F#4:2 E4:2 D4:4'] },
    { pan: 0.35, gain: 0.7, bars: [...same(2, [...DECK.mid, 'C#4:1 D4:1 E4:1 C#4:1 D4:3 C#4:1', 'A3:2 G3:2 F#3:4']).flat(),
      'C#4:3 D4:1 E4:2 C#4:2', 'D4:3 E4:1 F#4:2 C#4:2', 'D4:1 E4:1 F#4:2 G4:1 A4:1 B4:2', 'A4:2 G#4:2 E4:4', ...DECK.mid, 'G4:4 F#4:3 E4:1', 'D4:2 C#4:2 A3:4'] },
    { pan: 0.1, gain: 0.85, bars: [...same(2, [...DECK.low, 'A2:4 D3:3 A2:1', 'A2:4 D3:4']).flat(),
      'A2:4 A2:4', 'D3:4 D3:2 A2:2', 'D3:4 G3:1 A3:1 B3:2', 'E3:4 A2:4', ...DECK.low, 'G2:4 D3:3 A2:1', 'A2:4 D3:4'] },
  ] },
};
const pitch = name => { const [, n, s, o] = name.match(/^(.)([b#]?)(.)$/); return 440 * 2 ** (('C D EF G A B'.indexOf(n) + (s === '#') - (s === 'b') - 9) / 12 + (o - 4)); };
for (const tune of Object.values(SONGS)) tune.notes = tune.voices.flatMap(v => v.bars.flatMap((bar, i) => {
  let at = i * tune.bar;
  return bar.split(' ').filter(Boolean).map(n => { const [name, long] = n.split(':'), len = long * tune.bar / tune.eighths, note = { v, at, len, hz: pitch(name) }; at += len; return note; });
})).sort((a, b) => a.at - b.at);
let ear = null, song = null, chimes = null;   // the audio output, the performance going on, and the way out for single bells
let late = null;                           // what should ring as soon as the browser allows it
const chimed = play => { if (ear?.state === 'running') play(); else late = play; };
const unlock = () => {                     // browsers allow sound only after a tap or a click
  if (!sound || document.hidden) return;
  try {
    if (!ear) { if (navigator.audioSession) navigator.audioSession.type = 'ambient'; ear = new (window.AudioContext ?? window.webkitAudioContext)(); }
    const go = () => { late?.(); late = null; };
    if (ear.state !== 'running') ear.resume()?.then(go, () => {}); else go();
  } catch { ear = null; }
};
const voice = (ctx, out, n, at) => {       // a soft «oo» with a little bell on top
  const gain = ctx.createGain(), low = ctx.createBiquadFilter(), warm = ctx.createBiquadFilter(), pan = ctx.createStereoPanner?.() ?? ctx.createGain(), end = at + n.len * 0.94;
  low.type = 'lowpass'; low.frequency.value = 900 + n.hz; warm.type = 'peaking'; warm.frequency.value = 620; warm.gain.value = 7;
  if (pan.pan) pan.pan.value = n.v.pan;
  const loud = 0.11 * n.v.gain, on = Math.min(0.05, n.len * 0.25);
  gain.gain.setValueAtTime(0, at); gain.gain.linearRampToValueAtTime(loud, at + on); gain.gain.setTargetAtTime(loud * 0.7, at + on, 0.25); gain.gain.setTargetAtTime(0, end, 0.05);
  for (const off of [-5, 4]) {              // two singers, never quite in tune
    const o = ctx.createOscillator(); o.type = 'triangle'; o.frequency.value = n.hz; o.detune.value = off;
    if (n.len > 0.5) { const wob = ctx.createOscillator(), deep = ctx.createGain(); wob.frequency.value = 5.2; deep.gain.setValueAtTime(0, at); deep.gain.linearRampToValueAtTime(9, at + 0.5); wob.connect(deep).connect(o.detune); wob.start(at); wob.stop(end + 0.4); }
    o.connect(low); o.start(at); o.stop(end + 0.4);
  }
  low.connect(warm).connect(gain).connect(pan).connect(out);
  if (!n.v.lead) return;
  const bell = ctx.createOscillator(), ring = ctx.createGain();
  bell.frequency.value = n.hz * 2; ring.gain.setValueAtTime(0, at); ring.gain.linearRampToValueAtTime(0.035, at + 0.008); ring.gain.setTargetAtTime(0, at + 0.01, 0.18);
  bell.connect(ring).connect(pan); bell.start(at); bell.stop(at + 1.2);
};
const chime = () => { if (!chimes) { chimes = ear.createGain(); chimes.connect(ear.destination); } return chimes; };
const SCALE = [0.95, 0.38];                 // do, re, mi: seconds until the first note, and from one to the next
const scale = (wait = SCALE[0]) => {       // so that the child hears that the sound is on
  if (sound && ear) ['C5', 'D5', 'E5'].forEach((name, i) => voice(ear, chime(), { v: { pan: 0, gain: 1.2, lead: true }, len: SCALE[1], hz: pitch(name) }, ear.currentTime + wait + i * SCALE[1]));
};
const bell = (hz, loud = 0.1, wait = 0) => {   // a single one, for a star or for the last seconds of the year
  if (!sound || ear?.state !== 'running') return;
  const at = ear.currentTime + wait, out = chime();
  for (const [k, much, fade] of [[1, 1, 0.45], [2, 0.4, 0.26], [3, 0.14, 0.15], [4.2, 0.07, 0.09]]) {
    const o = ear.createOscillator(), gain = ear.createGain();
    o.frequency.value = hz * k; gain.gain.setValueAtTime(0, at); gain.gain.linearRampToValueAtTime(loud * much, at + 0.006); gain.gain.setTargetAtTime(0, at + 0.012, fade);
    o.connect(gain).connect(out); o.start(at); o.stop(at + fade * 7);
  }
};
const singNotes = ({ notes: NOTES }, t) => {   // t: seconds since the first note; plays whatever comes next
  if (!sound || ear?.state !== 'running') return hush();
  if (!song) { const out = ear.createGain(); out.gain.value = 0.8; out.connect(ear.destination); song = { out, next: 0, zero: ear.currentTime - t }; }
  if (Math.abs(ear.currentTime - t - song.zero) > 0.12) song.zero = ear.currentTime - t;   // the picture was held up
  for (; NOTES[song.next]?.at < t + 0.2; song.next++) if (NOTES[song.next].at > t - 0.05) voice(ear, song.out, NOTES[song.next], Math.max(ear.currentTime, song.zero + NOTES[song.next].at));
};
const fade = out => { if (out) { out.gain.setTargetAtTime(0, ear.currentTime, 0.08); setTimeout(() => out.disconnect(), 800); } };
const hush = () => { fade(song?.out); song = null; };   // stop singing at once

// ---- Reciting poems -------------------------------------------------------
// Now and then somebody knows a poem by heart. The others listen, clap and have something to say about it.
let poem = null, muse = rnd(...MUSE), told = [], wept = 0;   // told: the poems they have heard already, the last one at the end; wept: how many songs there had been at the last sad one
const unheard = poems => {                  // the ones they don't know yet, or else those they heard longest ago
  const left = poems.filter(p => !told.includes(p.title));
  return left.length ? left : [...poems].sort((a, b) => told.indexOf(a.title) - told.indexOf(b.title)).slice(0, Math.ceil(poems.length / 3));
};
const lifters = (men, c) => [-1, 1].map(s => men[men.indexOf(c) + s]).filter(o => o && tall(o) > tall(c) && cuddle([c, o], 0) === 'lift');   // neighbours who could pick him up
const startPoem = men => {
  const sad = turn - wept >= SORROW ? T.sad : null;
  const left = unheard(sad ? sad.poems : T.poems.filter(p => !p.if || MOMENTS[p.if]())), words = left.find(p => p.if) ?? pick(left);   // a poem for this very day goes first
  told = [...told.filter(t => t !== words.title), words.title];
  const poet = pickBy(men, c => (kind(c[0]) === 'dreamer' ? 3 : sad && kind(c[0]) === 'joker' ? 0.5 : 1) * (words.lift && lifters(men, c).length ? 8 : 1))[0], near = men.map(c => c[0]).filter(b => b !== poet).sort((a, b) => Math.abs(a.x - poet.x) - Math.abs(b.x - poet.x)), says = [];
  let at = 0.2;
  const say = (who, text, len, gap = 0.15) => { says.push({ who, text, at, len }); at += len + gap; };
  if (sad) { at = 1.4; say(poet, pick(sad.call), 2.4, 0.4); say(near[0], word(sad.ask, near[0], poet), 2, 0.6); }   // goes quiet first
  else { say(poet, pick(T.poemCall), 1.9); say(near[0], word(T.poemYes, near[0], poet), 1.6); }
  say(poet, words.intro ?? `${words.by}, «${words.title}»`, 2.6, 0.5);
  const start = says[2].at + 2.6 + 0.5;
  let last = at;             // where the last stanza begins
  for (const lines of words.lines) { last = at; for (const text of lines) say(poet, text, 1.45 + text.length * 0.045, 0.05); at += 0.5; }
  const end = at;
  if (sad) return { t: 0, poet, says, start, last, end, sad: { ...sad, ...words, cheer: [...shuffled(words.cheer), ...shuffled(sad.cheer)] }, close: Infinity };   // its own words go before the common ones
  at += 0.3; say(near[0], words.after, 2.2);
  if (near[1]) say(near[1], phrase(near[1], 'poemThanks', poet), 1.9);
  say(poet, pick(T.poemBow), 1.9);
  return { t: 0, poet, says, start, last, end, close: at + 0.2, fight: words.then === 'fight' && !calm ? near[0] : null };
};
const stopPoem = () => {
  if (!poem) return;
  if (!poem.sad && poem.t > poem.end) just.told = time;
  poem = null; muse = rnd(...REST); lull = Math.max(lull, 15); play = Math.max(play, 25); breath = rnd(1.5, 4);
};
const comforter = (men, poet, only = null, lift = false) => {   // the one next to the poet who can hug them, and where to stand for it; it is fine to stay put if there is no room
  const i = men.findIndex(c => c[0] === poet), others = balls.filter(o => !o.on && o !== poet), away = c => Math.abs(c[0].x - poet.x);
  const able = [men[i - 1], men[i + 1]].filter(c => c && (!only || c[0] === only) && !c[0].trip && !c[0].work && c[0].ground && Math.abs(c[0].y + c[0].r - poet.y - poet.r) < 80).sort((a, b) => away(a) - away(b));
  const options = able.map(c => {
    const root = c[0], side = Math.sign(root.x - poet.x) || 1, x = poet.x + side * (root.r + poet.r) * 1.15, how = cuddle(side < 0 ? [c, men[i]] : [men[i], c], 0) ?? 'pat';
    const free = x > L + root.r && x < R - root.r && others.every(o => o === root || Math.abs(o.x - x) > o.r + root.r + 4), near = away(c) < (root.r + poet.r) * (1 + HUG);
    return { root, how, to: !near && free ? x : null, ok: near || free };
  }).filter(o => o.ok);
  return (lift && options.find(o => lifters(men, men[i]).some(c => c[0] === o.root))) || (options.find(o => o.how !== 'pat') ?? options[0] ?? null);
};
const comfort = (men, dt) => {   // after a sad poem somebody comes closer and hugs the poet, and the others find some kind words
  const k = poem, { poet, sad } = k;
  if (!k.friend) {
    const c = comforter(men, poet, null, !!sad.lift), root = c?.root ?? men.map(c => c[0]).filter(b => b !== poet).sort((a, b) => Math.abs(a.x - poet.x) - Math.abs(b.x - poet.x))[0];
    const up = c?.how === 'lift' && sad.lift && tall(chain(root)) > tall(chain(poet)), text = word(up ? sad.lift : c ? sad.hug : sad.cheer.slice(0, 2), root, poet);
    k.friend = { ...c, root, up, t: 0, read: 1.1 + text.length * 0.04 }; k.says.push({ who: root, text, at: k.t, len: 1.4 + text.length * 0.05 });
  }
  const f = k.friend;
  if (!men.some(c => c[0] === f.root)) return stopPoem();
  f.t += dt;
  if (f.t < f.read) return;
  if (f.to) { f.root.trip = walk(f.root, f.to); f.to = null; f.off = true; }
  if (f.root.trip || f.t < f.read + 0.5 || !f.root.ground) return;
  const close = f.how, len = { hug: 5, lift: 5.6, pat: 4.6 }[close] ?? 0;
  if (close) embrace(men, poet, f.root, close, len, f.up ? sad.whee : null);
  poet.stay = f.root.stay = time + 25; just.poet = poet; just.cheered = time + len; cozy = Math.max(cozy, 60);
  const rest = shuffled(men.map(c => c[0]).filter(b => b !== poet && b !== f.root)), cheer = sad.cheer.filter(t => called(poet) || !t.includes('{')).map(t => fill(t, null, poet)).filter(t => !k.says.some(l => l.text === t));
  remark(poet, pick(sad.better), len + 0.3, 'laugh');
  (rest.length ? rest.slice(0, 2) : [f.root]).forEach((b, i) => remark(b, T.kinds[kind(b)]?.cheer && Math.random() < 0.5 ? pick(T.kinds[kind(b)].cheer) : cheer[i], len + 3.6 + 2.7 * i));
  stopPoem();
};
const recite = (dt, men) => {
  const k = poem, others = men.map(c => c[0]).filter(b => b !== k.poet);
  if (!others.length || others.length === men.length || held?.kid || project || k.t > k.close) { if (k.t > k.close) dare = k.fight; return stopPoem(); }
  if (k.poet.act) return;                    // busy for a moment, the poem goes on afterwards
  const t = k.t += dt, head = chain(k.poet).at(-1), near = others.reduce((a, b) => Math.abs(a.x - k.poet.x) < Math.abs(b.x - k.poet.x) ? a : b);
  if (k.sad && t > (k.start + k.end) / 2) wept = turn;   // heard most of it, no need to start again
  if (k.sad && t > k.end + 4.4) { comfort(men, dt); if (!poem) return; }
  const line = k.says.find(l => t >= l.at && t < l.at + l.len), sayE = line ? smooth(Math.min(t - line.at, line.at + line.len - t) / 0.2) : 0;
  const words = b => line?.who === b ? { say: line.text, sayE } : { say: null, sayE: 0 };
  const dir = Math.sign(near.x - k.poet.x) || 1, on = between(t, k.start - 0.3, k.end, 0.5);
  const sad = k.sad ? 1 - 0.6 * (k.sad.hope ? between(t, k.last, k.end + 0.6, 1.5) : 0) : 0, claps = k.end + (sad ? 1.2 : 0.1);   // after a sad poem it is quiet for a moment
  k.up = (k.up ?? 0) + ((line?.who === k.poet ? 1 : 0.3) - (k.up ?? 0)) * (1 - Math.exp(-5 * dt));   // the hand rises with every line
  if (sad && !on) k.poet.act = { kind: 'think', t, dir, e: smooth(Math.min(t, Math.abs(t - k.start + 0.3), Math.max(t < k.start ? 9 : 0, t - k.end)) / 0.4), sad, look: k.friend ? chain(k.friend.root).at(-1) : { x: head.x + dir * 40, y: head.y + 90 }, ...words(k.poet) };
  else k.poet.act = on ? { kind: 'recite', t, dir, e: on, up: k.up * (1 - sad * 0.35), sad, look: k.sad?.sky ? moonAt() : { x: head.x + dir * (40 + (calm ? 0 : Math.sin(t * (sad ? 0.5 : 0.9)) * 50)), y: head.y - 22 + sad * 50 }, ...words(k.poet) }
    : { kind: line?.who === k.poet ? 'talk' : 'listen', t, dir, e: 1, other: near, look: chain(near).at(-1), ...words(k.poet) };
  if (!calm) for (const b of chain(k.poet)) if (b.on) b.lean = Math.sin(t * (sad ? 0.8 : 1.3)) * b.r * 0.06 * on;
  others.forEach((root, i) => {
    if (root.act && root === k.friend?.root) Object.assign(root.act, words(root));
    if (root.act || root.trip?.t || root.work) return;   // whoever sets off right now goes on speaking
    const clap = between(t, claps + 0.15 * i, claps + 2.9 + 0.15 * i, 0.35), dir = Math.sign(k.poet.x - root.x) || 1;
    root.act = { kind: clap ? 'clap' : 'listen', t, dir, e: clap || 1, other: k.poet, look: head, ...words(root) };
    for (const b of chain(root)) if (b.on) b.lean = b.r * dir * (0.05 + 0.05 * clap);
  });
};

// ---- Little scenes --------------------------------------------------------
// Every few minutes they play something together: a snowball fight that ends in peace, hide-and-seek, a whisper game, or wishes on a shooting star.
// A scene is a generator, so it reads like a script: one thing after another, and each `yield` waits for the next picture.
let scene = null, play = rnd(90, 140), played = [], dare = null, lastRound = -150;   // played: the last scenes; dare: whoever wants a snowball fight right now
const crown = b => chain(b).at(-1);         // the head, to look at
const pass = function* (sec) { for (let t = scene.dt; t < sec; t += scene.dt) yield; };
const strike = (b, kind = null, look = null) => scene.wants.set(b, { kind, look });   // take up a pose, or let go of it
const utter = function* (who, text, { gap = 0.3, look = null, soft = false } = {}) {
  const len = 1.35 + text.length * 0.05;
  scene.lines.push({ who, text, look, soft, t: 0, len });
  yield* pass(len + gap);
};
const amused = function* (who, sec = 1.5) { for (const b of who) strike(b, 'giggle'); yield* pass(sec); for (const b of who) strike(b); };
const vacant = (b, x) => x > L + b.r + 12 && x < R - b.r - 12 && balls.every(o => o.on || o === b || Math.abs((o.trip?.to ?? o.x) - x) > o.r + b.r + 6);
const backOff = (a, b) => {                 // two who are too close to throw: who hops back, and where to
  if (Math.abs(a.x - b.x) > a.r + b.r + 60) return null;
  for (const [m, o] of [[a, b], [b, a]]) for (const more of [170, 130, 100, 75]) {
    const to = o.x + (Math.sign(m.x - o.x) || 1) * (a.r + b.r + more);
    if (vacant(m, to) && !balls.some(k => !k.on && k !== m && (k.x - m.x) * (to - k.x) > 0)) return { who: m, to };
  }
  return false;                             // no room at all
};
const embrace = (men, a, b, close, len, whee = null) => { // from here on it is a usual hug, and it ends or gets interrupted like any other; b is the one who comes closer
  const pair = men.filter(c => c[0] === a || c[0] === b);
  pairs.set(pair[0][0].id + '-' + pair[1][0].id, { wait: 6, next: null, pals: pals(pair), on: { t: 0, close, whee, chat: null, first: pair[0][0] === a ? 1 : 0, puffed: false, len, parts: [],
    small: tall(pair[0]) < tall(pair[1]) ? 0 : 1, homes: pair.map(c => c[0].spot), roots: pair.map(c => c[0]) } });
};
const together = (men, n) => { const i = Math.floor(rnd(0, men.length - n + 1)); return men.slice(i, i + n); };   // some who stand next to each other

const CASTS = {            // who takes part, or null if it can't be played now
  fight: men => {
    if (calm) return null;
    const options = men.slice(1).flatMap((c, i) => [[men[i], c], [c, men[i]]]).filter(([a, b]) => (!dare || a[0] === dare) && Math.abs(a[0].x - b[0].x) < 800
      && Math.min(a.at(-1).y, a.at(-2).y, b.at(-1).y, b.at(-2).y) > 60 && backOff(a[0], b[0]) !== false);
    return options.length ? { who: pickBy(options, ([a]) => THROWS[kind(a[0])] ?? 1).map(c => c[0]), from: 0, call: !dare } : null;
  },
  hide: men => men.length > 2 ? { who: shuffled(together(men, Math.min(men.length, 5)).map(c => c[0])) } : null,
  star: men => ({ who: shuffled(men.map(c => c[0])).slice(0, 5), star: streak() }),
  whisper: men => {
    if (men.length < 3) return null;
    const group = together(men, Math.min(men.length, pick([3, 4, 4]))), places = meeting(group, men), roots = group.map(c => c[0]);
    if (places.some((x, i) => i && x - places[i - 1] > (roots[i].r + roots[i - 1].r) * 1.7)) return null;   // too far apart to whisper
    const flip = Math.random() < 0.5;
    return { who: flip ? [...roots].reverse() : roots, places: new Map(roots.map((b, i) => [b, places[i]])) };
  },
  midnight: men => ({ who: men.map(c => c[0]) }),
  round: men => {
    if (men.length < 3) return null;
    const group = shuffled(together(men, Math.min(men.length, 5)).map(c => c[0])), round = pick(T.rounds.filter(r => r !== lastAsked)), says = shuffled(round.all), answers = new Map();
    let sour = false;
    for (const b of group.slice(1)) {
      if (!sour && kind(b) === 'grumbler') { sour = true; answers.set(b, round.grumbler); }
      else if (says.length) answers.set(b, says.pop());
    }
    lastAsked = round;
    return { who: [group[0], ...answers.keys()], round, answers };
  },
};
let lastAsked = null, lastChain = null;
const SCENES = {
  *fight(s) {
    const w = T.scenes.fight, [a, b] = s.who, rounds = s.from + pick([3, 3, 4]) - (s.from ? 1 : 0);
    let hurt = b, oops = false;
    if (s.call) yield* utter(a, word(w.call, a, b), { look: crown(b) });
    if (s.from) yield* utter(b, word(w.answer, b, a), { look: crown(a) });      // it has been hit already, and won't take it
    const back = backOff(a, b);
    if (back) { back.who.trip = walk(back.who, back.to); while (back.who.trip) yield; yield* pass(0.3); }
    for (let n = s.from; n < rounds; n++) {
      const [from, to] = n % 2 ? [b, a] : [a, b], beyond = s.men.filter(c => (c[0].x - to.x) * (to.x - from.x) > 0 && Math.abs(c[0].x - to.x) < 320).sort((c, d) => Math.abs(c[0].x - to.x) - Math.abs(d[0].x - to.x))[0]?.[0];
      const third = n && !oops && beyond && Math.random() < 0.45 ? beyond : null, shot = aim(s.men, from, third ?? to);
      if (!shot) break;
      s.landed = null;
      pitching = { ...shot, duel: true, look: crown(to), miss: n && !third ? shot.miss : null, say: n ? Math.random() < 0.7 ? word(w.back, from, to) : null : Math.random() < 0.6 ? word(T.pitch, from, to) : null };
      while (pitching || shots.length) yield;
      if (!s.landed) break;
      if (third) {
        oops = true; if (!s.who.includes(third)) s.who.push(third);
        yield* utter(third, word(w.third, third), { look: crown(from) });
        yield* utter(from, word(T.sorry.filter(t => t.includes('{you}')), from, third), { look: crown(third) });
      } else if (!s.landed.hit) yield* utter(to, word(w.miss, to), { look: crown(from) });
      else {
        hurt = to;
        const own = T.kinds[kind(to)]?.hits;
        yield* utter(to, word(!n ? w.answer : own && Math.random() < 0.4 ? own : w.hit, to, from), { look: crown(from) });
      }
      yield* pass(0.2);
    }
    const x = hurt, y = hurt === a ? b : a;                 // now they make it up
    yield* pass(0.5);
    yield* utter(x, w.peace[0], { look: crown(y) }); yield* utter(y, w.peace[1], { look: crown(x) });
    const c = comforter(s.men, x, y);
    if (c?.to) { y.trip = walk(y, c.to); while (y.trip) yield; yield* pass(0.3); }
    if (c) { strike(x, 'link', crown(y)); strike(y, 'link', crown(x)); }
    for (const [i, line] of w.rhyme.entries()) {
      if (i === w.rhyme.length - 1) scene.lines.push({ who: y, text: line, look: crown(x), t: 0, len: 1.35 + line.length * 0.05 });   // the last line together
      yield* utter(i % 2 ? y : x, line, { gap: 0.1, look: crown(i % 2 ? x : y) });
    }
    just.peace = time; cozy = Math.max(cozy, 60);
    if (c) embrace(s.men, x, y, c.how, { hug: 4, lift: 5.6, pat: 4 }[c.how]); else yield* amused([x, y]);
  },
  *hide(s) {
    const w = T.scenes.hide, [caller, ...others] = s.who, yes = shuffled(w.yes), eye = { x: 0, y: 0 };
    yield* utter(caller, word(w.call, caller), { look: crown(others[0]) });
    for (const [i, b] of others.slice(0, 2).entries()) yield* utter(b, word([yes[i]], b), { look: crown(caller), gap: 0.1 });
    let n = Math.floor(rnd(0, others.length)), it = null;   // counting out
    for (const line of w.rhyme) { it = others[n++ % others.length]; strike(caller, 'point', crown(it)); yield* utter(caller, line, { gap: 0.05, look: crown(it) }); }
    strike(caller); strike(it, 'seek');
    yield* pass(0.5);
    const hiders = shuffled(s.who.filter(b => b !== it));
    for (const [i, line] of w.count.entries()) {            // off they go, or they just hold their breath
      hiders.forEach((b, k) => { if (k % 2 !== i) return; strike(b, 'freeze'); if (!calm && b.ground && !b.trip && (k < 2 || Math.random() < 0.5)) leap(chain(b), s.men, false); });
      yield* utter(it, line);
    }
    while (hiders.some(b => b.trip)) yield;
    strike(it);
    yield* utter(it, word(w.go, it));
    strike(it, 'visor', eye);
    for (const side of shuffled([-1, 1])) { eye.x = it.x + side * 400; eye.y = crown(it).y - 10; yield* pass(1); }
    const [found, lucky] = hiders;
    yield* utter(found, word(w.here, found));               // gives himself away
    strike(it, 'point', crown(found));
    yield* utter(it, word(w.found, it, found), { look: crown(found) });
    strike(found); yield* utter(found, word(w.how, found, it), { look: crown(it) });
    strike(it); strike(lucky);
    yield* utter(lucky, word(w.last, lucky), { look: crown(it) });
    just.hid = time;
    yield* amused(s.who);
  },
  *star(s) {
    const w = T.scenes.star, [a, b] = s.who, wishes = shuffled(w.wishes);
    s.focus = s.star;
    yield* pass(0.9);
    strike(a, 'point', s.star);
    if (!b) {                                               // alone: there is only one thing to wish for
      yield* utter(a, w.alone[0]); strike(a, 'wish'); yield* pass(0.6); yield* utter(a, w.alone[1]); yield* pass(0.4);
      wished = true; alone = 0.4; return;
    }
    yield* utter(a, word(w.see, a, b)); strike(a);
    if (Math.random() < 0.4) yield* utter(b, word(w.mine, b), { look: s.star });
    yield* utter(b, word(w.quick, b, a), { look: crown(a) });
    s.focus = null;
    for (const m of s.who) { strike(m, 'wish'); yield* pass(0.15); }
    yield* pass(0.5);
    for (const [i, m] of shuffled(s.who).slice(0, 4).entries()) yield* utter(m, word([wishes[i]], m));
    strike(b, 'whisper', crown(a));
    yield* utter(b, word(w.hush, b, a), { look: crown(a) });
    just.star = time;
  },
  *whisper(s) {
    const w = T.scenes.whisper, row = s.who, first = row[0], last = row.at(-1), words = pick(w.chains.filter(c => c !== lastChain)), chain3 = row.length < 4 ? [words[0], words[2]] : words;
    lastChain = words;
    yield* utter(first, word(w.call, first), { look: crown(row[1]) });
    yield* utter(row[1], word(w.yes, row[1], first), { look: crown(first), gap: 0.1 });
    for (const b of row) { const to = s.places.get(b); if (Math.abs(to - b.x) > 6) b.trip = walk(b, to); }
    while (row.some(b => b.trip)) yield;
    yield* pass(0.4);
    for (let i = 0; i < row.length - 1; i++) {              // from ear to ear
      const [a, b] = [row[i], row[i + 1]];
      strike(a, 'whisper', crown(b)); strike(b, 'ear', crown(a));
      yield* pass(0.45); yield* utter(a, chain3[i], { soft: true, look: crown(b), gap: 0.1 });
      strike(a); strike(b); yield* pass(0.35);
    }
    yield* utter(last, words[3], { look: crown(first), gap: 0 });
    for (const b of row) if (b !== first && b !== last) strike(b, 'giggle');
    yield* pass(0.3);
    yield* utter(first, words[4], { look: crown(last) });
    yield* amused(row);
  },
  *round(s) {
    const [asker] = s.who, { ask, end } = s.round;
    yield* utter(asker, ask, { gap: 0.4 });
    for (const [b, text] of s.answers) yield* utter(b, text, { look: crown(asker) });
    yield* pass(0.3);
    yield* utter(asker, end, { gap: 0.1 });
    yield* amused(s.who.slice(1), 1.3);
  },
  *midnight(s) {           // the clock counts, they only say it aloud
    const w = T.newYear, title = document.querySelector('header').getBoundingClientRect(), sky = { x: title.x + title.width / 2, y: title.y + 30 };
    const say = (who, text, len) => s.lines.push({ who, text, look: sky, t: 0, len }), here = () => s.men.filter(c => s.who.includes(c[0]));
    const gather = () => {
      const men = here().filter(c => !c[0].trip), places = men.length ? meeting(men, s.men) : [];
      men.forEach((c, i) => { if (Math.abs(places[i] - c[0].x) > 6) c[0].trip = walk(c[0], places[i]); });
    };
    if (toMidnight() > 12 && s.who.length > 1) { yield* utter(pick(s.who), pick(T.carolCloser), { gap: 0 }); gather(); }
    s.focus = sky;
    for (let n = 11, left; (left = toMidnight()) > 0; yield) {
      if (left > 60) return;                                  // somebody has set the clock back
      if (Math.ceil(left) >= n) continue;
      n = Math.ceil(left); s.lines = [];
      bell([0, 587.33, 493.88, 440][n] ?? 392, 0.13);
      for (const b of n < 4 ? s.who : s.who.slice((10 - n) % s.who.length).slice(0, 1)) say(b, w.count[10 - n], 0.95);   // one after another, and the last three all together
    }
    welcome(); s.lines = [];
    const first = [...s.who].sort((a, b) => tall(chain(b)) - tall(chain(a)))[0];   // the tallest one, so that the wish covers nobody's face
    for (const b of s.who) { strike(b, 'cheer'); say(b, b === first ? w.wish : w.cheer, b === first ? 3 : 1.7); }
    for (let t = 0, next = 0; t < 3.2; t += s.dt) {
      if ((next -= s.dt) < 0 && s.who.length) { next = 0.7 / s.who.length + 0.1; const b = pick(s.who); if (!calm && b.ground) b.hop = 1; }
      yield;
    }
    s.wants.clear();
    gather(); do yield; while (s.who.some(b => b.trip));
    yield* pass(0.3);
    const men = here(), odd = men.length % 2, from = odd && Math.random() < 0.5 ? 1 : 0;
    const hug = i => {
      const pair = [men[i], men[i + 1]], [a, b] = pair.map(c => c[0]), gap = (b.x - a.x) / (a.r + b.r) - 1, how = cuddle(pair, gap) ?? 'pat';
      if (gap < HUG && s.who.includes(a) && s.who.includes(b)) embrace(s.men, a, b, how, { hug: 4.6, lift: 5.6, pat: 4.6 }[how]);
    };
    for (let i = from; i + 1 < men.length; i += 2) hug(i);
    if (!odd || men.length < 3) return;
    do yield; while (running().some(p => p.on.close));
    yield* pass(0.4);
    hug(from ? 0 : men.length - 2);                           // nobody is left out
  },
};
const startScene = (men, want = null, given = null) => {
  const able = men.filter(c => c[0].x > L && c[0].x < R && Math.abs(c[0].y + c[0].r - restY(c[0].x, c[0].r) - c[0].r) < 30), age = k => played.lastIndexOf(k);
  const kinds = want ? [want] : dare ? ['fight'] : shuffled(['fight', 'hide', 'star', 'whisper']).sort((a, b) => age(a) - age(b));   // what they have not played for longest
  for (const kind of kinds) {
    const cast = given ?? (able.length === men.length ? CASTS[kind](men) : null);
    dare = null;
    if (!cast) continue;
    if (kind !== 'round' && kind !== 'midnight') { played = [...played.filter(k => k !== kind), kind]; play = rnd(...PLAY); }
    const s = { kind, t: 0, dt: 0, men, lines: [], poses: new Map(), wants: new Map(), focus: null, star: null, landed: null, ...cast };
    s.run = SCENES[kind](s);
    return s;
  }
  return null;
};
const stopScene = () => {
  if (!scene) return;
  if (scene.kind === 'fight') quit();
  lull = scene.kind === 'midnight' ? 8 : Math.max(lull, 18); scene = null; muse = Math.max(muse, 25); play = Math.max(play, 25); toss = Math.max(toss, 40); breath = rnd(4, 9);
};
const playScene = (dt, men) => {
  const s = scene, free = () => men.map(c => c[0]).filter(b => b !== held && !running().some(p => p.on.close && p.on.roots.includes(b)));   // whoever is there and not in a hug
  if (s.kind === 'midnight') s.who = free();
  else if (held?.kid || project || s.t > 80 || !s.who.every(b => men.some(c => c[0] === b))) return stopScene();   // somebody was taken away
  s.dt = dt; s.men = men; s.t += dt;
  for (const l of s.lines) l.t += dt;
  s.lines = s.lines.filter(l => l.t < l.len);
  if (s.star) { fly(s.star, dt); if (s.star.t < 2) notice = { o: s.star, t: 0.3 }; }
  if (s.run.next().done) return stopScene();
  if (s.kind === 'midnight') s.who = free();
  const speaker = s.lines.at(-1)?.who;
  for (const root of s.who) {
    const l = s.lines.findLast(l => l.who === root), said = l ? { say: l.text, sayE: smooth(Math.min(l.t, l.len - l.t) / 0.2), soft: l.soft } : { say: null, sayE: 0 };
    const want = s.wants.get(root) ?? { kind: null }, p = s.poses.get(root) ?? { kind: null, e: 0, t: 0 };
    s.poses.set(root, p); p.t += dt;
    if (p.kind === want.kind) p.e = Math.min(1, p.e + dt / 0.25);
    else if ((p.e -= dt / 0.18) <= 0) Object.assign(p, { kind: want.kind, e: 0, t: 0 });   // the arms come back first
    if (root.act) { if (l) Object.assign(root.act, said); continue; }                       // on the way, or throwing
    const near = s.who.filter(b => b !== root).sort((a, b) => Math.abs(a.x - root.x) - Math.abs(b.x - root.x))[0], posing = p.kind && p.e > 0;
    const look = (posing && want.look) || l?.look || s.focus || crown(speaker && speaker !== root ? speaker : near ?? root), dir = Math.sign(look.x - root.x) || 1;
    root.act = { kind: posing ? p.kind : l ? 'talk' : 'listen', t: posing ? p.t : s.t, dir, e: posing ? smooth(p.e) : 1, look: posing && /freeze|wish|seek|ear/.test(p.kind) ? crown(root) : look, ...said };
    for (const b of chain(root)) if (b.on) b.lean = leaning(root.act, b);
  }
};

// ---- New Year -------------------------------------------------------------
// On the last evening of the year they come together, count down the last ten seconds by the clock of the device, and welcome the new year under
// a shower of sparks from the stars, with bells and without bangs. Whoever opens the game only on the first of January sees it once too, without the counting.
const EVE = 17, SHOWER = 16;               // seconds: they come together so long before midnight, and the stars sparkle so long after it
let greeted = 0, shower = null, sparks = [], broken = false;   // greeted: the last new year they have welcomed; broken: they could not do it, so the title and the stars carry on alone
const toMidnight = () => {                 // seconds until the new year; below zero on its first day until they have welcomed it
  const d = new Date(), y = d.getFullYear(), day = `${d.getMonth() + 1}/${d.getDate()}`;
  if (day === '12/31') { greeted = 0; return (new Date(y + 1, 0, 1) - d) / 1000; }   // another one is coming, even if somebody has already tried it out by changing the clock
  return day === '1/1' && greeted !== y ? (new Date(y, 0, 1) - d) / 1000 : Infinity;
};
const welcome = () => {
  greeted = new Date().getFullYear(); shower = { t: 0, next: 0, from: null };
  [523.25, 659.25, 783.99, 1046.5].forEach((hz, i) => bell(hz, 0.15, i * 0.12));
  turn = Math.ceil(turn / T.songs.length) * T.songs.length; wept = turn; muse = Math.max(muse, 60);   // the first song of the year is «Щедрик», and nobody is sad for a while
  store();
};
let lamp = null, asking = false;
const keepLit = async () => {              // the screen stays on while they wait: for the last ten minutes of the year and the first two of the next one
  const now = Date.now(), near = new Date(now + 6e5).getFullYear() > new Date(now - 12e4).getFullYear();
  if (!near) { lamp?.release(); lamp = null; }
  else if (!document.hidden && !asking && (!lamp || lamp.released)) {
    asking = true;
    try { lamp = await navigator.wakeLock.request('screen'); } catch {}   // some browsers have no such thing, others allow it only after a tap
    asking = false;
  }
};
const sprinkle = s => {                    // a star lets go of its sparks
  const color = pick(['#ffe7a0', '#ffd866', '#ffd866', '#ffb9a6', '#a6e6dc', '#bccaff']), n = W < 500 ? 30 : 44, far = clamp(Math.min(W, H) * 0.5, 190, 420), on = calm ? 0.45 : 0;
  s.hot = 1; bell(pick([523.25, 587.33, 659.25, 783.99, 880, 1046.5]), 0.045);
  sparks.push({ x: s.x, y: s.y, vx: 0, vy: 0, t: 0, len: 0.9, r: far * 0.34, color, glow: true });
  for (let i = 0; i < n; i++) {
    const a = (i + Math.random()) / n * TAU, v = far * (i % 3 ? rnd(0.85, 1.05) : rnd(0.3, 0.65)), vx = Math.cos(a) * v, vy = Math.sin(a) * v;
    sparks.push({ x: s.x + vx * on, y: s.y + vy * on, vx, vy, t: 0, len: rnd(1.7, 2.9), r: rnd(1.2, 2.5), color: i % 4 ? color : '#fffdf0' });
  }
};
const festive = dt => {                    // the title shows the numbers, large enough for everybody in the room
  const left = toMidnight(), title = $('title'), head = title.parentNode, eve = left > 0 && left < 12, counting = eve && left <= 10, wishing = !!shower && shower.t < SHOWER;
  for (const s of stars) if (s.hot > 0) s.hot -= dt * 1.4;
  if (moonlit > 0) moonlit -= dt * 0.7;
  if (!eve && !shower && !sparks.length && !head.className) return;
  const text = counting ? String(Math.ceil(left)) : wishing ? T.newYear.wish : T.title;
  if (title.textContent !== text) title.textContent = text;
  head.className = counting ? 'eve count' : eve || wishing ? 'eve' : '';
  title.style.opacity = counting ? 1 - 0.5 * smooth(Math.ceil(left) - left) : eve ? smooth((left - 10.1) / 0.8) : shower ? smooth(Math.abs(shower.t - SHOWER) / 0.5) : '';
  for (const p of sparks) {
    p.t += dt;
    if (calm || p.glow) continue;          // with reduced motion they only light up and fade
    const slow = Math.exp(-1.7 * dt);
    p.vx *= slow; p.vy = p.vy * slow + 70 * dt; p.x += p.vx * dt; p.y += p.vy * dt;
  }
  sparks = sparks.filter(p => p.t < p.len);
  if (!shower) return;
  shower.t += dt;
  if (shower.t < SHOWER - 2 && (shower.next -= dt) < 0) {
    const up = shuffled(stars.filter(s => !s.off && s.lit > 0.5 && s !== shower.from)).slice(0, 2).sort((a, b) => b.y - a.y);   // the lower one of two, there is more to see of it
    shower.next = calm ? 1.2 : shower.t < 1 ? 0.25 : rnd(0.35, 0.8);
    sprinkle(shower.from = up[0] ?? { x: W * rnd(0.15, 0.85), y: H * rnd(0.08, 0.3) });
  }
  if (shower.t > SHOWER + 0.5) { shower = null; title.style.opacity = ''; }
};

// The mouse rests on the button that ends it all: everybody panics in their own way until it leaves.
let scare = null;
const mix = list => [...list].sort(() => Math.random() - 0.5);
const frighten = () => {
  if (held || scare?.on || !snowmen().length || scene?.kind === 'midnight') return;
  const b = $('clear').getBoundingClientRect(), s = stage.getBoundingClientRect(), says = Object.entries(T.scared).map(([role, lines]) => [role, mix(lines)]);
  stopCarol(); stopPoem(); stopScene(); thread = promise = null; remarks = [];
  scare = { on: true, t: 0, left: 0, at: { x: b.x + b.width / 2 - s.x, y: b.y - s.y }, roles: mix(says), who: new Map() };
};
const panic = (dt, men) => {
  const s = scare, period = Math.max(5, men.length * 0.9 + 2);
  s.t += dt; if (!s.on) s.left += dt;
  if (s.left > 0.5) {
    scare = null;
    if (s.t > 1 && men.length) remark(pick(men)[0], pick(T.spared));
    return;
  }
  men.forEach((c, i) => {
    const root = c[0], head = c.at(-1), roles = s.roles.filter(r => men.length > 1 || r[0] !== 'blame');   // nobody else to blame
    let m = s.who.get(root);
    if (!m) { const n = s.who.size; s.who.set(root, m = { n, role: roles[n % roles.length] }); if (!calm && !n && root.ground && !root.trip && !root.work) root.hop = 1; }
    const [role, lines] = m.role, t = s.t - m.n * 0.12, e = smooth(t / 0.25) * (1 - smooth(s.left / 0.5)), talk = s.t - m.n * 0.9, turn = Math.floor(talk / period), at = talk - turn * period;
    m.say = lines[(Math.max(0, turn) + Math.floor(m.n / roles.length)) % lines.length];
    m.sayE = talk < 0 ? 0 : smooth(Math.min(at, 2.3 - at) / 0.2) * (1 - smooth(s.left / 0.2));
    m.lifts = [...pairs.values()].some(p => p.on?.close === 'lift' && p.on.roots.includes(root));
    if (m.lifts || root.act || root.trip || root.work || root.aloft || e <= 0) return;    // in the air or hands full
    const near = [men[i - 1], men[i + 1]].filter(Boolean).sort((a, b) => Math.abs(a[0].x - root.x) - Math.abs(b[0].x - root.x))[0], away = Math.sign(s.at.x - root.x) || 1;
    const dir = role === 'blame' && near ? Math.sign(near[0].x - root.x) || 1 : away;
    root.act = { kind: 'scared', role, t: s.t, dir, e, look: role === 'hide' ? { x: head.x, y: head.y } : s.at, say: m.say, sayE: m.sayE };
    for (const b of c) if (b.on) b.lean = -away * b.r * 0.1 * e;
  });
};

const socialize = dt => {
  for (const b of balls) if (b.kid && !b.on && b !== held) b.look = b.hat = null;   // the lowest ball is a belly, even if it was a head before: a face hidden there would come back without a body
  const unfinished = project && project.parts.length < 3 ? project.parts : [];   // no face before the head is on
  if (!held) for (const b of balls) if (b.on && !b.kid && !b.look && !unfinished.includes(b) && !(chain(b)[0].bare > time)) {
    b.look = newLook();
    if (chain(b).length === 2) introduce(b, T.face);
  }
  for (const b of balls) {  // a carried snowman still counts as standing at its own spot
    b.spot = b.carry ? b.carry.home : { x: b.x, y: b.y };
    b.aloft = !!b.carry; b.act = b.carry = null; b.lean = 0;
    if (b.fell && b.kid) b.act = { kind: 'fall', t: time, dir: 1, e: 1, up: 1, other: b };   // arms up!
    else if (b.flying && b.kid && !b.ground && b !== held) b.act = { kind: 'fall', t: time, dir: 1, e: 1, up: 1, other: b };
    else if (b.trip) b.act = { kind: 'hop', t: time, dir: Math.sign(b.trip.to - b.trip.from), e: 1, up: b.trip.air, look: { x: b.trip.to, y: b.y } };
  }
  if (project) {            // one arm on the ball, leaning into the push
    const p = project, ease = 1 - Math.exp(-8 * dt);
    p.e += ((p.phase === 'roll' || p.phase === 'lift') - p.e) * ease;
    p.up += ((p.phase === 'lift' || p.phase === 'done') - p.up) * ease;
    if (p.last) p.man.act = { kind: 'work', t: p.t, dir: p.side, e: p.e, up: p.up, ball: p.last, look: p.phase === 'done' ? p.parts.at(-1) : p.last };
    for (const b of chain(p.man)) if (b.on) b.lean = p.side * b.r * 0.14 * p.e * (1 - p.up);
  }
  const men = snowmen().filter(c => !c[0].fell).sort((a, b) => a[0].spot.x - b[0].spot.x), seen = new Set();
  const gapOf = (a, b) => (b[0].spot.x - a[0].spot.x - a[0].r - b[0].r) / (a[0].r + b[0].r);
  unstick(dt, men);
  if (falls.length) lastFall = time;
  for (const gone of falls) {   // everyone looks, the closest one says goodbye
    notice = { o: chain(gone).at(-1), t: 2.2 };
    const near = c => Math.abs(c[0].spot.x - gone.x);
    const who = men.filter(c => !c[0].aloft && !c[0].trip && c[0].spot.x > L && c[0].spot.x < R).sort((a, b) => near(a) - near(b))[0];
    if (who) byes = [...byes.filter(b => b.man !== who[0]), { man: who[0], o: notice.o, t: 0, kind: 'bye', len: 3.4, say: gone.kid ? word(T.bye, who[0], gone) : pick(T.byeBall) }];
  }
  for (const hero of landings) {   // the closest ones clap for a good landing
    const near = c => Math.abs(c[0].spot.x - hero.x);
    notice = { o: chain(hero).at(-1), t: 1.6 };
    const fans = men.filter(c => c[0] !== hero && !c[0].aloft && !c[0].trip && near(c) < Math.max(380, W * 0.3)).sort((a, b) => near(a) - near(b)).slice(0, 3);
    byes = byes.filter(b => !fans.some(c => c[0] === b.man));
    fans.forEach((c, i) => byes.push({ man: c[0], o: notice.o, t: -0.2 * i, kind: 'clap', len: 2.8, say: i === 0 ? phrase(c[0], 'bravo', hero) : null }));
  }
  if ([...falls, ...landings].some(b => b.kid)) { stopCarol(); stopPoem(); if (scene?.kind !== 'midnight') stopScene(); }   // something more important happened
  falls = []; landings = [];
  byes = byes.filter(b => (b.t += dt) < b.len && men.some(c => c[0] === b.man));
  for (const b of byes) {
    b.e = smooth(Math.min(b.t - 0.15, b.len - b.t) / 0.35);
    b.lifting = [...pairs.values()].some(p => p.on?.close === 'lift' && p.on.roots.includes(b.man));
    if (b.lifting) continue;    // hands full: only calls out, see below
    const dir = Math.sign(b.o.x - b.man.x) || 1;
    b.man.act = { kind: b.kind, t: b.t, dir, e: b.e, other: b.o, look: b.o, say: b.say };
    for (const part of chain(b.man)) if (part.on) part.lean = dir * part.r * (b.kind === 'bye' ? 0.2 : 0.08) * b.e;
  }

  if (scare) panic(dt, men);
  const left = toMidnight();
  if (left < EVE && (left > 0 || time > 5.5) && scene?.kind !== 'midnight') {   // whatever they are doing, nobody misses this
    if (men.length && !broken) {
      quit(); abandon(); stopCarol(); stopPoem(); stopScene(); scare = thread = promise = null; remarks = []; alone = Math.max(alone, 40);
      for (const p of running()) if (!p.on.close) p.on = null;
      scene = startScene(men, 'midnight', CASTS.midnight(men));
    } else if (left <= 0) welcome();
  }
  // Something for everybody, as soon as the two who are talking have finished: a song, a poem or a little scene.
  const show = carol || poem || scene || scare, idling = c => !c[0].act && !c[0].trip && !c[0].work && c[0].ground;
  if (men.length < 2) lull = Math.max(lull, 15);
  else if (!show && !held && !project) { lull -= dt; if (T.poems.length) muse -= dt; }
  play -= dt;
  const due = show || held || thread || men.length < 2 || left < 110 ? null : lull < 0 ? 'carol' : project ? null : muse < 0 && T.poems.length ? 'poem' : play < 0 || dare ? 'scene' : null;
  const wait = !!due || !!poem || !!scene || left < 32;   // so that nobody is in the middle of a song or a hug when the counting begins
  if (due && quiet > 2.5 && !project && !remarks.length && !pitching && !shots.length && men.every(idling) && !running().length) {
    if (due === 'carol') carol = startCarol(men); else if (due === 'poem') poem = startPoem(men); else { scene = startScene(men); if (!scene) play = 20; }
  }
  if (carol) perform(dt, men);
  if (poem) recite(dt, men);

  pitchSnow(dt, men, !wait && !thread && !talking() && !remarks.length && !byes.length);
  if (scene) playScene(dt, men);

  // Only one conversation at a time, or nobody could follow, and then it is quiet for a while. Whoever waited longest is next.
  const aside = remarks.some(r => r.say) || byes.some(b => b.say) || !!pitching || shots.length > 0;       // somebody calls out about something that just happened
  if (!talking()) breath -= dt;
  if (!thread && men.length > 1) cozy -= dt;
  if (promise && (promise.t += dt) > 9) promise = null;
  const standing = men.filter(c => !c[0].trip && !c[0].work);   // somebody leaping past or busy does not come between a pair
  for (const talk of [true, false]) for (let i = 1; i < standing.length; i++) {  // running acts first, then new ones
    const pair = [standing[i - 1], standing[i]], gap = gapOf(...pair), key = pair[0][0].id + '-' + pair[1][0].id;
    if (gap > NEAR || Math.abs(pair[0][0].spot.y - pair[1][0].spot.y) > 80) continue;
    seen.add(key);
    let p = pairs.get(key);
    if (!p) {                // they say hello once, and later only if somebody hops over
      const known = time - (met.get(pals(pair)) ?? -1e9) < FRIENDS, came = pair.some(c => time - c[0].came < 3);
      pairs.set(key, p = { wait: 1, pals: pals(pair), on: null, next: !known ? 'hello' : came && time - lastNear > 75 && Math.random() < 0.7 ? 'near' : null });
    }
    if (!!p.on !== talk) continue;
    if (p.on && pair.some(c => c[0].act)) { p.on = thread = null; p.wait = 2.5; continue; }   // a goodbye interrupts
    if (!p.on) {
      p.wait -= dt;
      if (p.wait > 0 || wait || scene || pair.some(c => c[0].act || !c[0].ground || c[0] === pitching?.target || shots.some(s => s.target === c[0]) || remarks.some(r => chain(r.head)[0] === c[0]))) continue;
      if (thread ? thread.pals !== p.pals : running().length || (promise ? !pair.some(c => c[0] === promise.root) : [...pairs.values()].some(o => o !== p && !o.on && (!o.next === !p.next ? o.wait < p.wait : o.next)))) continue;
      const what = p.next ?? 'chat', heads = pair.map(c => c.at(-1));
      if (talking() || aside || (what === 'chat' ? breath > 0 : what !== 'hug' && quiet < 0.8)) continue;
      let close = null, chat = null, first = Math.random() < 0.5 ? 0 : 1;
      const parts = [];
      p.next = null;
      if (what === 'chat') {
        if (!thread && !promise && men.length > 2 && time - lastRound > 400 && Math.random() < 0.35 && men.every(idling) && (scene = startScene(men, 'round'))) { lastRound = time; continue; }   // a question to everybody
        const how = !thread && !promise && cozy < 0 ? cuddle(pair, gap) : null;
        chat = how ? askHug(pair, how) : newChat(pair, gap, men);
      } else if (what === 'hug') {
        close = cuddle(pair, gap);
        if (!close) { thread = null; breath = rnd(3, 6); continue; }
      } else {
        if (what === 'near') { first = +(pair[1][0].came > pair[0][0].came); lastNear = time; }
        const other = 1 - first, tease = T.kinds[kind(heads[first])]?.tease, offer = what === 'hello' && tease && Math.random() < 0.6 ? word(tease, heads[first], heads[other]) : '';   // wants to tell a joke
        const texts = what === 'near' ? [word(T.near.come, heads[first], heads[other]), word(T.near.reply, heads[other], heads[first])] : [offer || phrase(heads[first], 'hello', heads[other]), null];
        if (offer) promise = { root: pair[first][0], t: 0 };
        texts[1] ??= offer ? pick(T.goOn) : phrase(heads[other], texts[0].endsWith('?') ? 'fine' : wears(pair[first]) && Math.random() < 0.35 ? 'niceHat' : 'reply', heads[first]);
        const talks = what === 'near' || offer, long = texts.map(t => 1.7 + t.length * 0.035);
        parts[first] = { ...(talks ? { say: texts[0], kind: 'talk' } : wave(heads[first], texts[0])), at: 0, len: long[0] };
        parts[other] = { ...(talks ? { say: texts[1], kind: 'talk' } : wave(heads[other], texts[1])), at: long[0] - 0.7, len: long[1] };
        met.set(p.pals, time);
      }
      p.on = { t: 0, what, close, chat, ...chat, first, puffed: false, len: { hug: 3.4, lift: 5.6 }[close] ?? chat?.len ?? parts[1 - first].at + parts[1 - first].len, parts,
        small: tall(pair[0]) < tall(pair[1]) ? 0 : 1, homes: pair.map(c => c[0].spot), roots: pair.map(c => c[0]) };
    }
    const on = p.on;
    if (!(aside && on.chat && on.lines.some(l => l.at > on.t && l.at <= on.t + dt))) on.t += dt;   // the next line waits until the others are done
    pair.forEach((c, me) => {
      if (on.chat) {
        const act = c[0].act = chatAct(on, me, me ? -1 : 1, pair[1 - me][0]);
        for (const b of c) if (b.on) b.lean = leaning(act, b);
        sneezing(act, c.at(-1), dt);
        if (act.say && act.say !== on.last) { on.last = act.say; if (!calm && act.say.endsWith('!')) c[0].hop = 1; }
        return;
      }
      const part = on.parts[me], t = on.close ? on.t : on.t - part.at, len = on.close ? on.len : part.len;
      const dir = me ? -1 : 1, e = smooth(Math.min(t, len - t) / 0.4), act = c[0].act = { me, t, dir, e, sayE: e, other: pair[1 - me][0], ...(on.close ? { kind: on.close, pats: me === on.first } : part) };
      let reach = Math.min(0.3, 0.12 + Math.max(0, gap) * 0.5) * (on.close ? 1 : 0.25);
      if (on.close === 'lift') {   // reach, raise, cuddle, lower, let go
        act.up = smooth(Math.min(t - 0.5, len - 0.6 - t) / 0.9);
        act.big = me !== on.small;
        if (act.big) reach = 0.42 - act.up * 0.3;
        else { reach = 0; act.say = on.whee ?? T.whee; act.sayE = act.up; }
      }
      for (const b of c) if (b.on) b.lean = dir * b.r * reach * c[0].act.e;
    });
    const third = on.third && men.find(c => c[0] === on.third);   // somebody next to them listens in, and may have something to add
    if (third && !third[0].act && idling(third)) {
      const dir = Math.sign(pair[0][0].x - third[0].x) || 1, l = on.lines.find(l => on.t < l.at + l.len), act = third[0].act = chatAct(on, 2, dir, pair[l?.who === 1 ? 1 : 0][0]);
      for (const b of third) if (b.on) b.lean = leaning(act, b);
    }
    if (on.close === 'lift') {
      const baby = pair[on.small][0], body = pair[1 - on.small].at(-2), side = on.small ? 1 : -1, home = on.homes[on.small];
      const up = baby.act.up, sway = calm ? 0 : Math.sin(on.t * 5) * 3;
      const x = body.x + side * (body.r * 0.75 + baby.r * 0.6), y = Math.min(home.y - 12, body.y + body.r * 0.7 - baby.r * 0.35);
      baby.carry = { home, x: home.x + (x - home.x) * up, y: home.y + (y + sway - home.y) * up };
    }
    if (on.close && on.t > (on.close === 'lift' ? 1.6 : 0.7) && !on.puffed) {
      on.puffed = true;
      const [a, b] = pair.map(c => c[c.length - 1]);
      for (let n = 0; n < 5; n++) hearts.push({ x: (a.x + b.x) / 2 + rnd(-16, 16), y: Math.min(a.y, b.y) - a.r * 0.6, s: rnd(4, 7), p: rnd(0, TAU), t: -n * 0.22 });
    }
    if (on.t > on.len) {
      p.on = null; p.wait = rnd(2.5, 6);
      if (on.then === 'hug') { p.next = 'hug'; p.wait = 0; }
      else if (on.then === 'fight') { thread = null; dare = on.from; }
      else if (on.parts.length && !on.close) {       // after a hello they often go on talking
        breath = rnd(0.8, 2);
        if (promise || Math.random() < 0.55) { thread = { pals: p.pals, roots: on.roots, left: 2, idle: 0 }; p.wait = 0; }
      } else if (on.chat && thread?.left > 0) { p.wait = 0; breath = rnd(0.7, 1.4); }
      else { thread = null; breath = rnd(...PAUSE); }
    }
  }
  for (const b of byes) if (b.lifting && b.man.act) Object.assign(b.man.act, { say: b.say, sayE: b.e, look: b.e > 0 ? b.o : null });
  if (scare) for (const [root, m] of scare.who) if (m.lifts && root.act?.big) Object.assign(root.act, { say: m.say, sayE: m.sayE, look: scare.at });
  if (notice && (notice.t -= dt) < 0) notice = null;

  if (held && press.far > 40 && !press.said) {
    press.said = true;
    if (held.look && !held.kid && press.body) {   // a head without its body; it does not talk while the others sing or recite
      const first = time - lastLost > 30, near = first && !chain(press.body).at(-1).look && nearest(press.body, men);
      if (!showing()) { lastLost = time; remark(held, pick(first ? T.headless.head : T.lifted)); }
      if (near && !showing()) remark(near, T.headless.friend, 1.8, 'point', press.body);
    } else if (held.kid && chain(held).at(-1).look) remark(held, pick(T.lifted));
  }
  if (held && press.fresh && !press.noted && held.ground && press.far > 90 && held.r > maxR() * 0.3) {   // a new ball is growing
    press.noted = true;
    if (!showing() && time - noticed > 55 && Math.random() < 0.5) { noticed = time; press.fan = nearest(held, men); }   // tells how it grows, step by step
    else if (!scene && !poem && !carol) notes(nearest(held, men), held.r > maxR() * 0.7 ? 'big' : 'roll');
  }
  if (held && press.fan && !showing()) {
    const step = press.step ?? 0;
    if (held.r > maxR() * [0, 0.5, 0.72, 9][step] && time - (press.told ?? -9) > 0.9) { press.step = step + 1; press.told = time; remark(press.fan, T.child.grow[step], 0, 'talk', held); }
  }
  const idle = men.filter(c => !c[0].act && !c[0].work && c[0].ground), still = !wait && !scene && !carol && !scare && !project && !thread && !promise && !talking() && !aside, lonely = men.length < 2;
  if (skill < 3 && lessons < 5 && !held && still && (lesson -= dt) < 0 && idle.length) { lesson = 40; lessons++; mutter = rnd(11, 20); remark(pick(idle)[0], T.teach[skill], 0, 'show'); }
  const stray = still && !held && quiet > 3 && skill > 1 && time - asked > 120 && balls.find(b => loose(b) && !b.look && b.ground && !b.work && !b.asked && time - (b.left ??= time) > 15);
  const finder = stray && nearest(stray, idle);
  if (finder && Math.abs(finder.x - stray.x) < 340) {   // whose is it? nobody's
    const other = nearest(finder, idle);
    asked = time; stray.asked = true; mutter = Math.max(mutter, 9);
    remark(finder, T.child.whose[0], 0, 'point', stray);
    if (other && Math.random() < 0.7) remark(other, T.child.whose[1], 2.4, 'talk', stray).about = stray;
  }
  // In the quiet somebody says a word to himself now and then, but mostly they just look at the sky, catch a snowflake or yawn.
  if (still && (mutter -= dt) < 0 && quiet > 4 && (lonely || !pairs.size || breath > 3) && idle.length) {
    const b = pick(idle)[0], own = T.kinds[kind(b)] ?? {}, how = pick(Object.keys(T.doing)), friend = [...pairs.values()].some(p => p.pals.split(',').includes(String(chain(b).at(-1).id)));
    mutter = lonely ? rnd(11, 20) : rnd(30, 55); fidget = rnd(4, 7);
    if (own.offer && friend && Math.random() < 0.5) { remark(b, pick(own.offer)); promise = { root: b, t: 0 }; breath = 0.6; }
    else if (Math.random() < 0.35) remark(b, pick(T.doing[how]), 0, how);
    else { const pose = { dreamer: 'gaze', grumbler: 'hips' }[kind(b)] ?? 'talk'; remark(b, phrase(b, 'solo'), 0, pose, pose === 'gaze' ? up() : null); }
  } else if (still && !remarks.length && (fidget -= dt) < 0 && quiet > 2 && idle.length) {
    const b = pick(idle)[0], how = pick(kind(b) === 'dreamer' ? ['gaze', 'gaze', 'flake'] : ['gaze', 'flake', 'flake', 'nose', 'yawn']);
    fidget = rnd(3.5, 8);
    if (fall === 2 && Math.random() < 0.5) remark(b, '', 0, 'gale', windward(chain(b).at(-1))); else remark(b, '', 0, how, how === 'gaze' ? up() : null);
  }
  if (!calm && !held && !wait && !scene && !carol && !scare && !pitching && !shots.length && (wander -= dt) < (men.length > 1 && !pairs.size && breath < -4 ? 12 : 0)) wander = travel(men) ? rnd(15, 27) : 2;   // sooner if they all stand apart and it is time to talk
  empty = balls.length ? 0 : empty + dt;
  if (empty > 15) {          // everything is gone and nothing new has come: a new evening begins
    cast();
    for (const b of balls) puff(b.x, b.y, 12, 120);
    introduce(balls.at(-1), T.born);
  }
  if (!project) {
    if (men.length !== 1) alone = rnd(...LONELY);
    else if (!held && !pitching && !shots.length && left > 90 && (alone -= dt) < 0 && idle.length) {
      if (!wished && !scene && Math.random() < 0.5 && plan(men[0], true) && (scene = startScene(men, 'star'))) alone = 60;   // first a wish, and then it comes true
      else if (!scene) {
        if (project = plan(men[0])) { if (!wished) remark(men[0][0], pick(T.bored)); }
        else { if (!calm) travel(men); alone = 6; }    // no room here, try another place
        wished = false;
      }
    }
  }
  if (melody.n > 6 && time - melody.at > 1.8) { melody.n = 0; stir('clap', 2.8, [pick(T.sky.bravo)]); }   // that was a whole tune
  if (ado && ((ado.t += dt) > ado.len || showing())) ado = null;
  if (ado) for (const c of men) {
    const root = c[0], head = c.at(-1), e = smooth(Math.min(ado.t, ado.len - ado.t) / 0.35);
    if (root.act && !['talk', 'listen'].includes(root.act.kind)) continue;
    root.act = { kind: ado.kind, t: ado.t, dir: ado.dir ?? (head.seed % 2 < 1 ? -1 : 1), e, up: 1, look: ado.look?.(head) ?? null };
    if (ado.lean) for (const b of c) if (b.on) b.lean = ado.lean * b.r * e;
  }
  remarks = remarks.filter(r => (r.t += dt) < r.len && balls.includes(r.head) && (!r.about || balls.includes(r.about)));
  for (const r of remarks) {
    const root = chain(r.head)[0], sayE = smooth(Math.min(r.t, r.len - r.t) / 0.25);
    const over = r.over && !['hug', 'lift', 'pat', 'fall', 'hop', 'work', 'throw'].includes(root.act?.kind);   // whoever has his hands full only says it
    if (r.t < 0 || !r.head.look || (root.act?.say && !r.over)) continue;
    if (root.act && !over) Object.assign(root.act, { say: r.say, sayE, soft: r.soft });
    else {
      const dir = r.look && r.look !== r.head ? Math.sign(r.look.x - r.head.x) || 1 : r.head.seed % 2 < 1 ? -1 : 1, act = root.act = { kind: r.how, t: r.t, dir, e: sayE, sayE, say: r.say, look: r.look, soft: r.soft, up: 1 };
      const note = Math.floor((r.t - SCALE[0]) / SCALE[1]);
      if (r.how === 'recite' && !calm && note >= 0 && note < 3 && note !== r.note) { r.note = note; hum.push({ x: r.head.x - dir * r.head.r * 1.4, y: r.head.y - r.head.r, t: 0, p: rnd(0, TAU), two: note > 1 }); }
      if (r.how === 'flake') act.look = { x: r.head.x + dir * 60, y: r.head.y - 40 + Math.min(1, r.t / 1.2) * 45 };   // follows it down
      if (r.how === 'laugh') for (const b of chain(root)) if (b.on) b.lean = shake(b) * sayE;
    }
  }
  for (const key of pairs.keys()) if (!seen.has(key)) pairs.delete(key);
  for (const k of hearts) { k.t += dt; if (k.t > 0) k.y -= 34 * dt; }
  hearts = hearts.filter(k => k.t < 1.8);
  for (const n of hum) { n.t += dt; n.y -= 30 * dt; n.x += Math.sin(n.p + n.t * 3) * 14 * dt; }
  hum = hum.filter(n => n.t < 2.2);

  quiet = men.some(c => c[0].act?.say && (c[0].act.sayE ?? c[0].act.e) > 0.2) ? 0 : quiet + dt;
  if (thread) {              // one of the two was taken away, or something else holds them up
    const p = [...pairs.values()].find(p => p.pals === thread.pals);
    if (p?.on) thread.idle = 0; else if (!p || (thread.idle += dt) > 6) { thread = null; breath = Math.max(breath, 3); }
  }
  if (time > mouse.rest) mouse.seen = false;   // the finger is long gone: look around again
  const row = men.map(c => c.at(-1)), watch = watched(), speaker = men.find(c => c[0].act?.say && (c[0].act.sayE ?? c[0].act.e) > 0.2)?.at(-1);
  for (const b of balls) {  // heads turn to whatever happens, to a moving pointer, or else to whoever speaks or a neighbour
    if (b.kid || !b.look) continue;
    const act = chain(b)[0].act, busy = act && act.e > 0 && (act.look || act.other);
    const i = row.indexOf(b), near = i < 0 ? [] : [row[i - 1], row[i + 1]].filter(Boolean), friend = speaker && speaker !== b ? speaker : near[Math.floor((time + b.seed * 7) / 5) % near.length];   // everybody listens to whoever speaks
    let tx = Math.sin(time * 0.5 + b.seed) * 0.5, ty = 0;   // all alone: look around
    if (busy || notice || watch || friend) {
      const o = busy ? act.look ?? chain(act.other).at(-1) : notice?.o ?? (watch ? mouse : friend), dx = o.x - b.x, dy = o.y - b.y, d = Math.hypot(dx, dy) + (busy ? 15 : 60);
      tx = dx / d; ty = dy / d;
    }
    const ease = 1 - Math.exp(-9 * dt);
    b.tx += (tx - b.tx) * ease; b.ty += (ty - b.ty) * ease;
  }
};

// ---- Physics --------------------------------------------------------------
const step = dt => {
  if (project) build(dt);
  for (const b of balls.filter(b => !b.on).flatMap(chain)) {   // from the ground up
    if (b.on) {             // stacked: spring to the spot on top of the ball below
      const p = b.on, firm = chain(b)[0] === held, k = firm ? 2400 : 520, c = firm ? 98 : 38;   // no swaying in the hand
      b.vx += ((p.x - p.vx * dt + b.lean - b.x) * k + (p.vx - b.vx) * c) * dt;
      b.vy += ((slotY(p, b) - p.vy * dt - b.y) * k * 2 + (p.vy - b.vy) * c * 1.6) * dt;
      b.x += b.vx * dt; b.y += b.vy * dt;
      if (firm) b.x = clamp(b.x, p.x + b.lean - b.r * 0.12, p.x + b.lean + b.r * 0.12);
      b.a *= Math.exp(-4 * dt);
      continue;
    }
    if (b === held) {
      const e = 1 - Math.exp(-22 * dt), ox = b.x, oy = b.y;
      b.x += (mouse.x + press.dx - b.x) * e;
      b.y += (mouse.y + press.dy - b.y) * e;
      b.ground = false;
      if (b.x > L && b.x < R) {
        const gy = restY(b.x, b.r);
        if (b.y >= gy - 1) {
          b.ground = true;
          if (!b.kid) (b.look ? cover : gather)(b, b.x - ox);
          b.y = restY(b.x, b.r);
          b.a += (b.x - ox) / b.r;
        }
      }
      const most = b.ground ? 700 : 1500;
      b.vx = clamp((b.x - ox) / dt, -most, most); b.vy = clamp((b.y - oy) / dt, -most, most);
      continue;
    }
    if (b.carry) {
      const e = 1 - Math.exp(-20 * dt), dx = (b.carry.x - b.x) * e, dy = (b.carry.y - b.y) * e;
      b.x += dx; b.y += dy; b.vx = dx / dt; b.vy = dy / dt; b.ground = false; b.hop = 0;
      continue;
    }
    if (b.trip) { ride(b, dt); continue; }
    if (b.work) continue;    // moved by build()
    if (b.hop && b.ground) { b.vy = -210; b.ground = false; }
    b.hop = 0;
    b.vy += 1800 * dt;
    b.x += b.vx * dt; b.y += b.vy * dt;
    b.ground = false;
    if (b.x > L && b.x < R) {
      const gy = restY(b.x, b.r);
      if (b.y >= gy) {
        if (b.thrown && loose(b)) { b.y = gy; b.broken = true; continue; }
        b.thrown = false;
        if (b.flying) { b.flying = false; if (b.kid) landings.push(b); }
        if (b.vy > 260) { puff(b.x, gy + b.r, 8, b.vy * 0.15); b.vy *= -0.16; } else b.vy = 0;
        b.y = gy; b.ground = true;
        const slope = (surf(clamp(b.x + b.r, L, R)) - surf(clamp(b.x - b.r, L, R))) / (2 * b.r);
        if (Math.abs(slope) > 0.3 && (!b.kid || b.vx)) b.vx += slope * 500 * dt;   // a snowman who stands does not start sliding
        b.vx *= Math.exp(-3.2 * dt);
        if (Math.abs(b.vx) < 5) b.vx = 0;
        b.a += b.vx * dt / b.r;
      }
    } else {                // slipping past the corner of the ledge
      if (!b.fell && b.y > top) { b.fell = true; falls.push(b); }
      const ex = b.x <= L ? L : R, dx = b.x - ex, dy = b.y - Math.max(b.y, top), d = Math.hypot(dx, dy) || 1;
      if (d < b.r) {
        if (b.thrown && loose(b)) { b.broken = true; continue; }
        const nx = dx / d || (ex === L ? -1 : 1), ny = dy / d, v = b.vx * nx + b.vy * ny;
        b.x += nx * (b.r - d); b.y += ny * (b.r - d);
        if (v < 0) { b.vx -= v * nx; b.vy -= v * ny; }
        b.vx += Math.sign(nx || 1) * 60 * dt;
      }
    }
  }
  collide();
  for (const b of balls.filter(b => b.broken)) burst(b);
  const lost = balls.filter(b => !b.on && b !== held && b.y > H + b.r * 2 + 20).flatMap(chain);
  if (lost.length) balls = balls.filter(b => !lost.includes(b));
};
const shove = (b, dx) => {  // makes room on the snow, but a snowman does not end up over the edge that way
  b.x = !b.kid ? b.x + dx : dx < 0 ? Math.max(b.x + dx, Math.min(b.x, L + b.r + 14)) : Math.min(b.x + dx, Math.max(b.x, R - b.r - 14));   // it slopes down there
};
const collide = () => {
  for (const a of balls) {
    if (a.on || a === held || a.broken || a.carry || a.trip || a.work) continue;
    for (const b of balls) {
      if (b === a || b.broken || chain(b)[0].carry || chain(b)[0].trip || (chain(b)[0].work && !a.thrown) || (held && chain(held).includes(b))) continue;
      const dx = a.x - b.x, dy = a.y - b.y, reach = (a.r + b.r) * 0.96, d = Math.hypot(dx, dy) || 0.01;
      if (d >= reach || chain(a).includes(b)) continue;
      const nx = dx / d, ny = dy / d;
      const speed = (b.vx - a.vx) * nx, stacks = !a.ground && a.vy >= 0 && ny < -0.6 && fits(a, b);
      if (loose(a) && (a.thrown || (loose(b) && speed > SMASH && !stacks))) {
        a.broken = true;
        if (loose(b)) b.broken = true;
        else {              // snowmen only wobble, and complain
          if (b.on) { b.vx += a.vx * 0.5; b.vy += a.vy * 0.2; }
          remark(b, phrase(b, 'hits'));
          if (!grudge && time - lastGlass > 20 && Math.random() < 1 / 3 && chain(b).at(-1).look) grudge = { man: chain(b)[0], t: 0 };
        }
        break;
      }
      if (stacks) { attach(a, b); break; }
      const side = Math.sign(dx) || (a.seed > b.seed ? 1 : -1), gap = reach - d;
      if (a.ground) {
        const share = b.on ? 1 : b.r ** 2 / (a.r ** 2 + b.r ** 2);
        shove(a, side * Math.min(gap, 3) * share);
        if (!b.on) shove(b, -side * Math.min(gap, 3) * (1 - share));
        if (a.vx * side < 0) { if (!b.on) b.vx += a.vx * 0.5; a.vx *= -0.2; }
      } else {
        a.x += (Math.abs(nx) < 0.2 ? side * 0.3 : nx) * Math.min(gap, 6);
        a.y += ny * Math.min(gap, 6);
        const v = a.vx * nx + a.vy * ny;
        if (v < 0) { a.vx -= v * nx * 1.2; a.vy -= v * ny * 1.2; }
        if (ny < -0.25 && a.vx * side < 80) a.vx += side * 6;   // slides off whoever it lies on
      }
    }
  }
};

// ---- Falling snow ---------------------------------------------------------
const newFlake = (anywhere = false) => ({
  x: rnd(-0.15, 1.15) * W, y: anywhere ? rnd(0, H) : rnd(-60, -5),
  z: rnd(0.45, 1), p: rnd(0, TAU), a: rnd(0, TAU), s: rnd(-1.5, 1.5),
});
const snowfall = dt => {
  const f = FALL[fall], want = Math.round(f.n * clamp(W, 500, 2200) / 1000);
  while (flakes.length < want) {   // extra flakes trail in over a full screen height, not as one band
    const k = newFlake(true);
    if (time > 0.1) k.y -= H;
    flakes.push(k);
  }
  const gust = f.wind * (0.7 + 0.5 * Math.sin(time * 0.35));
  for (const k of flakes) {
    k.a += k.s * dt;
    k.x += (gust + Math.sin(time * 1.1 + k.p) * 12) * k.z * dt;
    k.y += f.v * (0.5 + k.z) * dt;
    let done = k.y > H + 8;
    if (k.z > 0.62 && k.x > L && k.x < R && k.y > surf(k.x) && k.y < top + 30) {
      if (depth(k.x) < DEEP) deposit(k.x, f.add, 14);
      done = true;
    } else if (k.x > L && k.x < R && k.y > top) done = true;
    if (!done && k.z > 0.8) done = balls.some(b => (k.x - b.x) ** 2 + (k.y - b.y) ** 2 < (b.r - 3) ** 2);
    if (done) Object.assign(k, newFlake(), { dead: flakes.length > want });
  }
  if (flakes.length > want) flakes = flakes.filter(k => !k.dead);
  for (const p of bits) { p.t -= dt; p.vy += 420 * dt; p.x += p.vx * dt; p.y += p.vy * dt; }
  bits = bits.filter(p => p.t > 0 && !(p.vy > 0 && p.x > L && p.x < R && p.y > surf(p.x) + 2));
};

// ---- Drawing --------------------------------------------------------------
const grain = (() => {      // paper-like speckle laid over all snow
  const c = document.createElement('canvas'); c.width = c.height = 160;
  const x = c.getContext('2d');
  for (let i = 0; i < 900; i++) {
    x.fillStyle = Math.random() < 0.6 ? 'rgba(120,130,145,.16)' : 'rgba(255,255,255,.5)';
    x.fillRect(rnd(0, 160), rnd(0, 160), rnd(0.6, 1.8), rnd(0.6, 1.8));
  }
  return g.createPattern(c, 'repeat');
})();
const oval = (x, y, rx, ry = rx, a = 0) => { g.beginPath(); g.ellipse(x, y, rx, ry, a, 0, TAU); g.fill(); };
const line = (color, width, ...pts) => {
  g.strokeStyle = color; g.lineWidth = width; g.lineCap = g.lineJoin = 'round';
  g.beginPath(); pts.forEach(([x, y], i) => i ? g.lineTo(x, y) : g.moveTo(x, y)); g.stroke();
};

const drawLedge = () => {
  g.beginPath();
  g.moveTo(L - 3, top + 13);
  g.quadraticCurveTo(L - 4, top + 2, L + 3, surf(L + 3));
  for (let x = L + 6; x < R - 3; x += CELL) g.lineTo(x, surf(x));
  g.lineTo(R - 3, surf(R - 3));
  g.quadraticCurveTo(R + 4, top + 2, R + 3, top + 13);
  g.quadraticCurveTo(R - 6, top + 5, R - 22, top + 4);
  for (let x = R - 24; x > L + 22; x -= 8) g.lineTo(x, top + 3.5 + Math.sin(x * 0.021) * 1.6 + Math.sin(x * 0.057) * 1.1);
  g.quadraticCurveTo(L + 6, top + 5, L - 3, top + 13);
  g.closePath();
  g.fillStyle = '#e9e9e5'; g.fill();
  g.save(); g.clip();
  g.fillStyle = grain; g.fillRect(L - 6, top - 100, R - L + 12, 120);
  g.fillStyle = 'rgba(40,48,62,.2)';
  for (const b of balls) if (!b.on && b.x > L && b.x < R) {
    const up = clamp(1 - (restY(b.x, b.r) - b.y) / 160, 0, 1);
    if (up) oval(b.x - b.r * 0.25, surf(b.x) + 3, b.r * up, 5 * up);
  }
  g.restore();
};

const outline = b => {
  g.beginPath();
  for (let i = 0; i < 44; i++) {
    const t = i / 44 * TAU, r = b.r * (1 + 0.018 * Math.sin(2 * t + b.seed) + 0.013 * Math.sin(3 * t + b.seed * 2.3) + 0.006 * Math.sin(7 * t + b.seed));
    g.lineTo(Math.cos(t) * r, Math.sin(t) * r);
  }
  g.closePath();
};
const drawBall = b => {
  g.save();
  g.translate(b.x, b.y); g.rotate(b.a);
  outline(b);
  g.fillStyle = '#c3c8cf'; g.fill(); g.clip();
  g.rotate(-b.a);           // the light stays put while the ball turns
  g.fillStyle = '#efeeea'; oval(b.r * 0.13, -b.r * 0.15, b.r * 0.99);
  g.rotate(b.a);
  g.fillStyle = grain; g.fillRect(-b.r * 1.1, -b.r * 1.1, b.r * 2.2, b.r * 2.2);
  g.restore();
};

// A snowman's outfit and features live in the head ball's `look`.
const drawLimb = (sx, sy, hx, hy, r, look, bow, out = 0) => {   // bow: how far the elbow hangs down, out: how far it sticks out
  const w = Math.max(1.6, r * 0.09), cx = (sx + hx) / 2 + out * r, cy = (sy + hy) / 2 + bow * r;
  const a = Math.atan2(hy - cy, hx - cx), [main, , light] = PALETTE[look.color];
  g.strokeStyle = '#7a5a45'; g.lineWidth = w; g.lineCap = 'round';
  g.beginPath(); g.moveTo(sx, sy); g.quadraticCurveTo(cx, cy, hx, hy); g.stroke();
  g.save(); g.translate(hx, hy); g.rotate(a);
  if (look.arms) {          // mitten
    g.fillStyle = main; oval(r * 0.08, -r * 0.14, r * 0.07, r * 0.11, 0.5); oval(r * 0.16, 0, r * 0.2, r * 0.14);
    g.fillStyle = light; g.beginPath(); g.roundRect(-r * 0.09, -r * 0.13, r * 0.12, r * 0.26, r * 0.04); g.fill();
  } else {                  // twig fingers
    for (const t of [-0.75, 0, 0.6]) line('#7a5a45', w * 0.75, [-r * 0.06, 0], [Math.cos(t) * r * 0.27, Math.sin(t) * r * 0.27]);
  }
  g.restore();
};
// Arms are drawn in three layers: 'under' every snowman, at the 'back' of their own body, or in 'front' of everyone.
const drawArms = (c, layer) => {
  if (c.length < 2) return;   // a head on its own has none
  const head = c[c.length - 1], body = c[c.length - 2], r = body.r, act = c[0].act;
  for (const s of [-1, 1]) {
    let sx = body.x + s * r * 0.8, own = 'back', out = 0;
    const sy = body.y - r * 0.2;
    const rest = -0.6 + (calm ? 0 : Math.sin(time * 1.4 + body.seed) * 0.05);
    let hx = sx + s * Math.cos(rest) * r * 0.8, hy = sy + Math.sin(rest) * r * 0.8, bow = 0.08;
    if (act && act.e > 0) {
      let tx = hx, ty = hy;
      if (act.kind === 'hug') {
        // reach level with the own shoulders, around whichever part of the friend is there
        own = s === act.dir ? 'front' : 'under';
        if (s === act.dir) {
          const y = body.y + r * (act.me ? 0.2 : -0.12);
          const o = chain(act.other).slice(0, -1).reduce((m, b) => Math.abs(b.y - y) < Math.abs(m.y - y) ? b : m);
          tx = o.x + act.dir * o.r * 0.15; ty = clamp(y, o.y - o.r * 0.6, o.y + o.r * 0.6); bow = 0.2 * act.e;
        }
        else {              // the far arm goes behind both bodies, to the friend's back
          const o = chain(act.other).at(-2);
          tx = o.x - act.dir * o.r * 0.1; ty = clamp(body.y - r * 0.3, o.y - o.r * 0.6, o.y + o.r * 0.6);
        }
      } else if (['lift', 'fall', 'hop', 'cheer'].includes(act.kind)) {
        if (act.big) {      // the near arm goes round behind the little one's back, the far hand holds it from below
          const o = act.other, near = s === act.dir;
          own = near ? 'under' : 'front';
          tx = o.x + act.dir * o.r * (near ? 0.98 : -0.3); ty = o.y + o.r * (near ? -0.2 : -0.3 + 0.95 * act.up); bow = near ? 0.12 : 0.4 * act.up;
        } else {            // arms up!
          const a = -1.05 + (calm ? 0 : Math.sin(act.t * 10 + s) * 0.25), up = act.up ?? 1;
          tx = hx + (sx + s * Math.cos(a) * r - hx) * up; ty = hy + (sy + Math.sin(a) * r - hy) * up;
        }
      } else if (act.kind === 'work') {   // the near hand pushes the ball
        if (s === act.dir) { const o = act.ball; own = 'front'; tx = o.x - s * o.r * 0.55; ty = o.y - o.r * 0.55; bow = 0.15; }
        else { tx = sx + s * r * 0.75; ty = sy - r * 0.35; }
      } else if (act.kind === 'clap') {
        own = 'front';
        tx = body.x + s * r * (calm ? 0.12 : 0.1 + 0.42 * Math.abs(Math.sin(act.t * 9))); ty = body.y - r * 0.05; bow = 0.3 * act.e;
      } else if (act.kind === 'talk') {   // hands move along with the words
        const a = rest - (calm ? 0.1 : 0.22 + 0.2 * Math.sin(act.t * 7 + s * 1.3)) * act.sayE;
        tx = sx + s * Math.cos(a) * r * 0.85; ty = sy + Math.sin(a) * r * 0.85;
      } else if (act.kind === 'recite') {   // a hand on the heart, the other one paints the words
        if (s === act.dir) { const a = rest - 0.15 - act.up * (calm ? 0.4 : 0.5 + 0.12 * Math.sin(act.t * 2.4)); tx = sx + s * Math.cos(a) * r * 0.95; ty = sy + Math.sin(a) * r * 0.95; }
        else { own = 'front'; tx = body.x + s * r * 0.2; ty = body.y - r * 0.3; bow = 0.35; }
      } else if (act.kind === 'think') {   // the chin rests in a hand
        own = 'front';
        if (s === act.dir) { tx = head.x + s * head.r * 0.3; ty = head.y + head.r * 0.86; bow = 0.4; }
        else { tx = body.x + s * r * 0.15; ty = body.y + r * 0.25; bow = 0.35; }
      } else if (act.kind === 'pat') {     // a hand on the friend's shoulder
        if (s === act.dir && act.pats) {
          const y = body.y - r * 0.3, o = chain(act.other).slice(0, -1).reduce((m, b) => Math.abs(b.y - y) < Math.abs(m.y - y) ? b : m);
          own = 'front'; tx = o.x - s * o.r * 0.45; ty = clamp(y, o.y - o.r * 0.6, o.y + o.r * 0.6) + (calm ? 0 : Math.sin(act.t * 6) * r * 0.05); bow = -0.1;
        }
      } else if (act.kind === 'sing') {   // one hand holds the star, the other keeps time
        const a = s === act.side ? -0.8 : rest - 0.3 - act.sway * 0.25;
        tx = sx + s * Math.cos(a) * r * 0.85; ty = sy + Math.sin(a) * r * 0.85;
      } else if (act.kind === 'scared') {
        const sway = calm ? 0 : Math.sin(act.t * 3.5 + body.seed) * r * 0.04;
        if (act.role === 'hide') { own = 'front'; tx = head.x + s * head.r * 0.32; ty = head.y - head.r * 0.14; bow = 0.25; }
        else if (act.role === 'beg') { own = 'front'; tx = body.x + s * r * 0.09; ty = body.y - r * 0.4 + sway; bow = 0.35; }
        else if (act.role === 'up') { const a = -1.15 + s * sway / r * 2; tx = sx + s * Math.cos(a) * r; ty = sy + Math.sin(a) * r; }
        else if (s === act.dir) { tx = sx + s * r * 1.1; ty = sy - r * 0.05 + sway; bow = 0; }
        else { tx = sx + s * r * 0.55; ty = sy - r * 0.75; }
      } else if (act.kind === 'throw') {
        if (s === act.dir) { own = 'front'; tx = sx + s * act.arm[0] * r; ty = sy + act.arm[1] * r; }
        else { tx = sx + s * r * 0.85; ty = sy - r * 0.2; }
      } else if (act.kind === 'laugh') {   // both hands on the belly
        own = 'front'; tx = body.x + s * r * 0.4; ty = body.y + r * 0.3 + (calm ? 0 : Math.sin(time * 15) * r * 0.05); bow = 0.35;
      } else if (act.kind === 'groan') {   // a hand over the eyes
        if (s === act.dir) { own = 'front'; tx = head.x + s * head.r * 0.12; ty = head.y - head.r * 0.1; bow = 0.3; }
      } else if (act.kind === 'nose') {
        if (s === act.dir) { own = 'front'; tx = head.x + s * head.r * 0.42; ty = head.y + head.r * 0.2 + (calm ? 0 : Math.sin(act.t * 9) * head.r * 0.05); bow = 0.3; }
      } else if (act.kind === 'yawn') {
        if (s === act.dir) { own = 'front'; tx = head.x + s * head.r * 0.5; ty = head.y + head.r * 0.55; bow = 0.3; }
        else { tx = sx + s * r * 0.55; ty = sy - r * 0.8; }
      } else if (act.kind === 'show') {    // points down at the snow
        if (s === act.dir) { tx = sx + s * r * 0.85; ty = sy + r * (0.75 + (calm ? 0 : Math.sin(act.t * 5) * 0.12)); }
      } else if (act.kind === 'flake') {   // an open hand for a snowflake
        if (s === act.dir) { tx = sx + s * r * 0.95; ty = sy - r * 0.35; }
      } else if (act.kind === 'point') {   // at somebody, or up at the sky; the other hand on the hip
        if (s === act.dir) { const o = act.look ?? chain(act.other).at(-1), a = Math.atan2(clamp((o.y - sy) / (Math.abs(o.x - sx) || 1), -1.6, 0.3), 1); tx = sx + s * Math.cos(a) * r * 1.1; ty = sy + Math.sin(a) * r * 1.1; bow = 0; }
        else { own = 'front'; tx = body.x + s * r * 0.7; ty = body.y + r * 0.4; out = s * 1.15 * act.e; bow = 0.1; }
      } else if (act.kind === 'gale') {    // one hand holds the hat from behind, clear of the face, and the other one pushes against the wind
        if (s !== act.dir) { own = 'front'; tx = head.x + s * head.r * 0.84; ty = head.y - head.r * 0.6; bow = -0.1 * act.e; out = s * 0.5 * act.e; }
        else { const a = 0.1 + (calm ? 0 : Math.sin(act.t * 9 + body.seed) * 0.08); tx = sx + s * Math.cos(a) * r * 0.95; ty = sy + Math.sin(a) * r * 0.95; }
      } else if (act.kind === 'balance') { // arms wide, like on a tightrope
        const a = -0.08 + (calm ? 0 : Math.sin(act.t * 5) * 0.28 * s); tx = sx + s * Math.cos(a) * r * 1.1; ty = sy + Math.sin(a) * r * 1.1; bow = 0;
      } else if (act.kind === 'dizzy') {   // a hand on the head, the other one looks for something to hold on to
        if (s === act.dir) { own = 'front'; tx = head.x + s * head.r * 0.95; ty = head.y - head.r * 0.28; bow = -0.2 * act.e; out = s * 0.6 * act.e; }
        else { const a = -0.1 + (calm ? 0 : Math.sin(act.t * 3.4) * 0.22); tx = sx + s * Math.cos(a) * r * 1.05; ty = sy + Math.sin(a) * r * 1.05; bow = 0; }
      } else if (act.kind === 'hips') {    // both hands on the hips
        own = 'front'; tx = body.x + s * r * 0.7; ty = body.y + r * 0.4; out = s * 1.15 * act.e; bow = 0.1;
      } else if (act.kind === 'seek') {    // the eyes are covered, no peeking
        own = 'front'; tx = head.x + s * head.r * 0.32; ty = head.y - head.r * 0.14; bow = 0.25;
      } else if (act.kind === 'visor') {   // a hand over the eyes to see further
        if (s === act.dir) { own = 'front'; tx = head.x + s * head.r * 1.02; ty = head.y - head.r * 0.5; bow = -0.42 * act.e; out = s * 0.7 * act.e; }
      } else if (act.kind === 'whisper') { // a hand by the mouth
        if (s === act.dir) { own = 'front'; tx = head.x + s * head.r * 0.86; ty = head.y + head.r * 0.42; bow = 0.1; out = s * 0.45 * act.e; }
      } else if (act.kind === 'ear') {     // a hand behind the ear
        if (s === act.dir) { own = 'front'; tx = head.x + s * head.r * 1.04; ty = head.y - head.r * 0.08; bow = 0.1; out = s * 0.5 * act.e; }
      } else if (act.kind === 'giggle') {  // a hand over the mouth
        if (s === act.dir) { own = 'front'; tx = head.x + s * head.r * 0.2; ty = head.y + head.r * 0.62; bow = 0.35; }
      } else if (act.kind === 'wish') {    // hands together
        own = 'front'; tx = body.x + s * r * 0.09; ty = body.y - r * 0.42; bow = 0.35;
      } else if (act.kind === 'link') {    // hand in hand, up and down with the rhyme
        if (s === act.dir) { own = 'front'; tx = act.look ? (body.x + act.look.x) / 2 : sx + s * r * 0.4; ty = body.y - r * 0.12 + (calm ? 0 : Math.sin(time * 5.2) * r * 0.14); bow = 0.12; }
      } else if (act.kind === 'freeze') {  // arms down, not a move
        tx = body.x + s * r * 1.02; ty = body.y + r * 0.5; bow = 0;
      } else if (act.kind === 'cold') {    // hugs himself to keep warm
        own = 'front'; tx = body.x - s * r * 0.28; ty = body.y + r * (s > 0 ? -0.12 : 0.04); bow = 0.3;
      } else if (act.kind === 'five') {    // a hand up for a high five
        if (s === act.dir) { tx = sx + s * r * 0.6; ty = sy - r * 0.78; }
      } else if (act.kind === 'sneeze') {  // first the arms go up, then a hand to the nose
        const burst = smooth((act.t - SNEEZE) / 0.1);
        if (s === act.dir) { own = 'front'; tx = head.x + s * head.r * 0.4; ty = head.y + head.r * (0.75 - 0.5 * burst); bow = 0.3; } else { tx = sx + s * r * 0.6; ty = sy - r * 0.5 * (1 - burst); }
      } else if (['listen', 'gaze', 'shut'].includes(act.kind)) {  // arms at rest
      } else if (s === (act.kind === 'bye' ? act.dir : -act.dir)) {
        if (act.kind === 'tip') { tx = head.x + s * head.r * 0.78; ty = head.y - head.r * (0.62 + 0.4 * act.e); }
        else { const a = -1 + (calm ? 0 : Math.sin(act.t * 11) * 0.38); tx = sx + s * Math.cos(a) * r; ty = sy + Math.sin(a) * r; }
      }
      const far = Math.hypot(tx - sx, ty - sy), most = r * (['gale', 'dizzy'].includes(act.kind) ? 2.05 : s === act.dir && !['scared', 'seek', 'visor', 'ear'].includes(act.kind) ? 1.3 : 1.6);   // arms do not stretch
      if ((own === 'front' || act.big) && far > most) { tx = sx + (tx - sx) * most / far; ty = sy + (ty - sy) * most / far; }
      if (own === 'front') sx += s * r * 0.18 * (1 - act.e);   // comes round the edge of the body, without a jump
      hx += (tx - hx) * act.e; hy += (ty - hy) * act.e;
    }
    if (act && s === (act.kind === 'sing' ? act.side : act.dir)) act.hand = { x: hx, y: hy, r };
    if (own === layer) drawLimb(sx, sy, hx, hy, r, head.look, bow, out);
  }
};
const drawButtons = (b, look) => {
  const r = b.r;
  for (const k of [-0.28, 0.08, 0.44]) {
    const x = b.x + Math.sin(b.seed + k * 9) * r * 0.03, y = b.y + k * r;
    if (look.btn === 2) {   // wooden toggles
      g.fillStyle = '#8a5f3c'; g.beginPath(); g.roundRect(x - r * 0.15, y - r * 0.05, r * 0.3, r * 0.1, r * 0.05); g.fill();
    } else {
      g.fillStyle = look.btn ? PALETTE[look.color][0] : '#26282b'; oval(x, y, Math.max(1.5, r * (look.btn ? 0.095 : 0.075)));
    }
  }
};
const drawNeck = (b, look) => {
  const r = b.r, [main, dark, light] = PALETTE[look.color], s = b.seed % 2 < 1 ? -1 : 1;
  g.save(); g.translate(b.x, b.y + r * 0.76); g.scale(s, 1);
  const band = (lo, hi) => {
    g.beginPath(); g.moveTo(-r * 0.78, -r * 0.2); g.quadraticCurveTo(0, r * 0.22, r * 0.78, -r * 0.2);
    g.lineTo(r * 0.76, lo); g.quadraticCurveTo(0, hi, -r * 0.76, lo); g.closePath(); g.fill();
  };
  if (look.neck < 2) {      // plain or striped scarf
    g.fillStyle = main;
    g.beginPath(); g.moveTo(r * 0.3, 0); g.lineTo(r * 0.68, -r * 0.02); g.lineTo(r * 0.78, r * 0.78); g.lineTo(r * 0.42, r * 0.84); g.closePath(); g.fill();
    for (const y of look.neck ? [0.3, 0.46, 0.62] : [0.62]) line(light, r * 0.07, [r * (0.35 + y * 0.08), r * y], [r * (0.68 + y * 0.1), r * (y - 0.03)]);
    g.fillStyle = main; band(r * 0.1, r * 0.5);
    if (look.neck) for (const x of [-0.55, -0.28, 0, 0.26]) line(light, r * 0.07, [r * x, r * (0.02 - x * x * 0.6)], [r * x, r * (0.24 - x * x * 0.5)]);
    g.fillStyle = dark; oval(r * 0.48, r * 0.13, r * 0.17, r * 0.15);
  } else if (look.neck === 2) { // bow tie
    g.fillStyle = main;
    for (const k of [-1, 1]) { g.beginPath(); g.moveTo(0, r * 0.12); g.quadraticCurveTo(k * r * 0.3, -r * 0.2, k * r * 0.52, -r * 0.12); g.quadraticCurveTo(k * r * 0.44, r * 0.14, k * r * 0.52, r * 0.42); g.quadraticCurveTo(k * r * 0.3, r * 0.42, 0, r * 0.12); g.fill(); }
    g.fillStyle = dark; oval(0, r * 0.13, r * 0.13, r * 0.15);
  } else {                  // collar with a bell
    g.fillStyle = main; band(-r * 0.02, r * 0.38);
    g.fillStyle = '#e0b34a'; oval(0, r * 0.36, r * 0.19);
    line('#8a6420', Math.max(1, r * 0.04), [-r * 0.13, r * 0.38], [r * 0.13, r * 0.38]);
    g.fillStyle = '#8a6420'; oval(0, r * 0.46, r * 0.04);
  }
  g.restore();
};
const drawFace = (b, look, act) => {
  const r = b.r, coal = '#222427', [main, dark] = PALETTE[look.color];
  // Features sit on a sphere that turns, so the whole face points where the snowman looks.
  const yaw = b.tx * 0.72, pitch = b.ty * 0.24;
  const at = (u, v) => {
    const a = Math.asin(u / Math.sqrt(1 - v * v)) + yaw, q = Math.asin(v) + pitch;
    return { x: b.x + Math.cos(q) * Math.sin(a) * r, y: b.y + Math.sin(q) * r, k: Math.max(0.25, Math.cos(a)) };
  };
  const trace = pts => { g.beginPath(); pts.forEach(p => g.lineTo(p.x, p.y)); };
  if (look.blush) {
    g.fillStyle = 'rgba(232,112,100,.36)';
    for (const s of [-1, 1]) { const p = at(s * 0.54, 0.2); oval(p.x, p.y, r * 0.15 * p.k, r * 0.1); }
  }
  const scared = act?.kind === 'scared' ? act.e : 0, wide = 1 + 0.35 * (act?.kind === 'balance' ? act.e : scared);   // big eyes
  const shut = (act?.kind === 'hug' && act.e > 0.6) || (scared > 0.6 && act.role === 'hide') || (act?.big && act.up > 0.8 && !act.look) || (['laugh', 'yawn', 'groan', 'giggle', 'seek', 'freeze', 'wish', 'shut', 'sneeze'].includes(act?.kind) && act.e > 0.5) || (act?.kind === 'gale' && act.e > 0.5 && !calm && Math.sin(act.t * 2.6 + b.seed) > 0.2), blink = !calm && (time + b.seed) % 4.3 < 0.13 ? 0.15 : 1;
  const dizzy = act?.kind === 'dizzy' && act.e > 0.4
  const sad = act?.sad ? act.sad * act.e : 0;
  for (const s of [-1, 1]) {
    const p = at(s * 0.31, -0.16);
    if (sad > 0.2) { const a = at(s * 0.17, -0.5 - 0.1 * sad), b = at(s * 0.47, -0.42 + 0.02 * sad); line(coal, Math.max(1.2, r * 0.055), [a.x, a.y], [b.x, b.y]); }   // brows
    if (shut) {             // eyes closed, smiling
      g.strokeStyle = coal; g.lineWidth = Math.max(1.4, r * 0.07); g.lineCap = 'round';
      g.beginPath(); g.ellipse(p.x, p.y + r * 0.05, r * 0.13 * p.k, r * 0.12, 0, Math.PI, TAU); g.stroke();
    } else if (dizzy) {     // everything goes round
      const spiral = Array.from({ length: 22 }, (_, i) => { const a = i * 0.62 + s * (calm ? 0 : time * 6), k = r * (0.02 + i * 0.0078); return [p.x + Math.cos(a) * k * p.k, p.y + Math.sin(a) * k]; });
      g.fillStyle = '#fff'; oval(p.x, p.y, r * 0.21 * p.k, r * 0.21); line(coal, Math.max(1, r * 0.042), ...spiral);
    } else if (look.eyes === 1) {
      g.fillStyle = '#fff'; g.strokeStyle = '#8d949e'; g.lineWidth = Math.max(0.8, r * 0.03);
      g.beginPath(); g.ellipse(p.x, p.y, r * 0.18 * wide * p.k, r * 0.2 * wide * blink, 0, 0, TAU); g.fill(); g.stroke();
      g.fillStyle = coal; oval(p.x + b.tx * r * 0.07 * p.k, p.y + b.ty * r * 0.08, r * 0.1 * p.k, r * 0.11 * blink);
    } else {
      const [w, h] = [[0.1, 0.12], , [0.075, 0.18], [0.08, 0.09]][look.eyes];
      g.fillStyle = coal; oval(p.x, p.y, r * w * wide * p.k, r * h * wide * blink);
    }
    if (look.eyes === 3) {  // round glasses
      g.strokeStyle = dark; g.lineWidth = Math.max(1, r * 0.055);
      g.beginPath(); g.ellipse(p.x, p.y, r * 0.23 * p.k, r * 0.22, 0, 0, TAU); g.stroke();
    }
  }
  if (look.eyes === 3) { const p = at(-0.09, -0.18), q = at(0.09, -0.18); line(dark, Math.max(1, r * 0.055), [p.x, p.y], [q.x, q.y]); }

  if ((act?.kind === 'yawn' && act.e > 0.3) || (act?.kind === 'sneeze' && act.e > 0.3 && act.t < SNEEZE)) {
    const m = at(0, 0.48), k = act.e; g.fillStyle = '#4a2529'; oval(m.x, m.y, r * 0.15 * m.k, r * (0.1 + 0.13 * k));
  } else if ((act?.kind === 'bye' && act.e > 0.3) || act?.kind === 'fall' || scared > 0.3 || (act?.kind === 'sing' && act.open) || (act?.say && act.kind !== 'sing' && act.kind !== 'laugh' && act.kind !== 'sneeze' && !calm && (act.sayE ?? act.e) > 0.6 && Math.sin(time * 17) > 0)) {   // startled or speaking
    const m = at(0, 0.47); g.fillStyle = '#4a2529'; oval(m.x, m.y, r * 0.1 * m.k, r * 0.13);
  } else if (sad > 0.5) {
    trace([-3, -2, -1, 0, 1, 2, 3].map(i => at(i * 0.07, 0.46 + i * i * 0.011)));
    g.strokeStyle = coal; g.lineWidth = Math.max(1.3, r * 0.06); g.lineCap = g.lineJoin = 'round'; g.stroke();
  } else if (look.mouth === 2 || (['laugh', 'cheer'].includes(act?.kind) && act.e > 0.3)) { // laughing
    trace([[-0.27, 0.36], [0, 0.4], [0.27, 0.36], [0.2, 0.53], [0.09, 0.61], [-0.09, 0.61], [-0.2, 0.53]].map(([u, v]) => at(u, v)));
    g.closePath(); g.fillStyle = '#7a2f35'; g.strokeStyle = '#7a2f35'; g.lineWidth = r * 0.05; g.lineJoin = 'round'; g.fill(); g.stroke();
  } else if (look.mouth === 0) {   // row of coal
    g.fillStyle = coal;
    for (let i = -2; i <= 2; i++) { const p = at(i * 0.15, 0.5 - i * i * 0.035); oval(p.x, p.y, r * 0.045 * Math.sqrt(p.k), r * 0.045); }
  } else if (look.mouth === 1) { // drawn smile
    trace([-3, -2, -1, 0, 1, 2, 3].map(i => at(i * 0.1, 0.5 - i * i * 0.016)));
    g.strokeStyle = coal; g.lineWidth = Math.max(1.3, r * 0.06); g.lineCap = g.lineJoin = 'round'; g.stroke();
  } else {                  // moustache
    const m = at(0, 0.52); g.fillStyle = coal; oval(m.x, m.y, r * 0.1 * m.k, r * 0.035);
    g.fillStyle = '#6b4a35';
    for (const s of [-1, 1]) { const p = at(s * 0.17, 0.33); oval(p.x, p.y, r * 0.22 * p.k, r * 0.085, s * 0.3); }
  }

  const n = at(0, 0.08), nx = (n.x - b.x) / r, ny = (n.y - b.y) / r;
  if (look.nose === 2) {    // round red nose
    g.fillStyle = '#d2453f'; oval(n.x + nx * r * 0.1, n.y + ny * r * 0.1, r * 0.16);
    g.fillStyle = 'rgba(255,255,255,.55)'; oval(n.x + nx * r * 0.1 + r * 0.05, n.y + ny * r * 0.1 - r * 0.06, r * 0.045);
  } else {                  // carrots: medium, stubby and very long
    const [len, w] = [[1, 0.125], [0.55, 0.16], , [1.6, 0.1]][look.nose];
    const ex = nx * len * r, ey = (ny * len + 0.06) * r, d = Math.hypot(ex, ey) || 1, px = -ey / d * w * r, py = ex / d * w * r;
    g.fillStyle = '#e8803f'; oval(n.x, n.y, w * r);
    g.beginPath(); g.moveTo(n.x + px, n.y + py); g.lineTo(n.x + ex, n.y + ey); g.lineTo(n.x - px, n.y - py); g.fill();
    g.fillStyle = '#f2a063'; oval(n.x + ex * 0.25 + r * 0.02, n.y + ey * 0.25 - r * 0.03, w * r * 0.35);
    if (d > r * 0.3) line('#c5602a', Math.max(0.8, r * 0.03), [n.x + ex * 0.35 + px * 0.6, n.y + ey * 0.35 + py * 0.6], [n.x + ex * 0.37, n.y + ey * 0.37]);
  }
};
const drawHat = (b, look, lean, lift) => {
  const r = b.r, [main, dark, light] = PALETTE[look.color];
  if (b.hat === null || b.hat >= HATS) return;
  g.save(); g.translate(b.x + b.tx * r * 0.06, b.y - r * (0.62 + lift * 0.45)); g.rotate(lean + (b.seed % 1 - 0.5) * 0.18 + b.tx * 0.05);
  if (b.hat === 0) {        // top hat
    g.fillStyle = '#34373b'; g.beginPath(); g.moveTo(-r * 0.56, 0); g.lineTo(-r * 0.62, -r * 0.98); g.quadraticCurveTo(0, -r * 1.1, r * 0.62, -r * 0.98); g.lineTo(r * 0.56, 0); g.fill();
    g.fillStyle = '#4a4e53'; g.fillRect(r * 0.38, -r * 0.95, r * 0.12, r * 0.72);
    g.fillStyle = main; g.fillRect(-r * 0.575, -r * 0.27, r * 1.15, r * 0.22);
    g.fillStyle = '#34373b'; oval(0, 0, r * 0.98, r * 0.14);
  } else if (b.hat === 1) { // knitted beanie
    g.fillStyle = light; oval(0, -r * 0.78, r * 0.23);
    g.fillStyle = main; g.beginPath(); g.moveTo(-r * 0.8, 0); g.bezierCurveTo(-r * 0.8, -r * 0.9, r * 0.8, -r * 0.9, r * 0.8, 0); g.fill();
    for (const k of [-0.4, 0, 0.4]) line(dark, r * 0.05, [r * k, -r * 0.2], [r * k * 0.7, -r * 0.54]);
    g.fillStyle = light; g.beginPath(); g.roundRect(-r * 0.87, -r * 0.16, r * 1.74, r * 0.3, r * 0.13); g.fill();
  } else if (b.hat === 2) { // bucket
    g.fillStyle = main; g.beginPath(); g.moveTo(-r * 0.74, r * 0.04); g.lineTo(-r * 0.5, -r * 0.82); g.lineTo(r * 0.5, -r * 0.82); g.lineTo(r * 0.74, r * 0.04); g.fill();
    g.fillStyle = dark; g.beginPath(); g.moveTo(-r * 0.3, r * 0.04); g.lineTo(-r * 0.24, -r * 0.82); g.lineTo(-r * 0.5, -r * 0.82); g.lineTo(-r * 0.74, r * 0.04); g.fill();
    line(light, r * 0.1, [-r * 0.77, r * 0.04], [r * 0.77, r * 0.04]);
  } else if (b.hat === 3) { // stocking cap
    g.fillStyle = main; g.beginPath(); g.moveTo(-r * 0.78, 0); g.quadraticCurveTo(-r * 0.5, -r * 1.05, r * 0.2, -r * 1.1); g.quadraticCurveTo(r * 0.95, -r * 1, r * 1.08, -r * 0.32); g.quadraticCurveTo(r * 0.75, -r * 0.7, r * 0.6, -r * 0.55); g.quadraticCurveTo(r * 0.72, -r * 0.3, r * 0.78, 0); g.fill();
    g.fillStyle = '#efeeea'; oval(r * 1.08, -r * 0.26, r * 0.19);
    g.beginPath(); g.roundRect(-r * 0.88, -r * 0.15, r * 1.76, r * 0.3, r * 0.15); g.fill();
  } else if (b.hat === EARMUFFS) {
    g.strokeStyle = dark; g.lineWidth = r * 0.13; g.lineCap = 'round';
    g.beginPath(); g.arc(0, r * 0.62, r * 1.05, Math.PI * 1.03, Math.PI * 1.97); g.stroke();
    g.fillStyle = main; for (const s of [-1, 1]) oval(s * r * 1.02, r * 0.6, r * 0.22, r * 0.32);
    g.fillStyle = light; for (const s of [-1, 1]) oval(s * r * 1.02 + r * 0.05, r * 0.52, r * 0.08, r * 0.12);
  } else if (b.hat === 5) { // beret
    line(dark, r * 0.1, [r * 0.12, -r * 0.45], [r * 0.2, -r * 0.68]);
    g.fillStyle = main; oval(r * 0.14, -r * 0.2, r * 1.02, r * 0.34, -0.12);
    g.fillStyle = dark; g.beginPath(); g.roundRect(-r * 0.72, -r * 0.06, r * 1.44, r * 0.17, r * 0.08); g.fill();
  } else {                  // wide-brimmed felt hat
    g.fillStyle = '#8a5f3c'; g.beginPath(); g.moveTo(-r * 0.6, 0); g.quadraticCurveTo(-r * 0.6, -r * 0.85, -r * 0.3, -r * 0.8); g.quadraticCurveTo(0, -r * 0.62, r * 0.3, -r * 0.8); g.quadraticCurveTo(r * 0.6, -r * 0.85, r * 0.6, 0); g.fill();
    g.fillStyle = main; g.fillRect(-r * 0.59, -r * 0.27, r * 1.18, r * 0.2);
    g.fillStyle = '#734c2e'; g.beginPath(); g.moveTo(-r * 1.32, -r * 0.2); g.quadraticCurveTo(0, r * 0.14, r * 1.32, -r * 0.2); g.quadraticCurveTo(r * 0.8, r * 0.2, 0, r * 0.2); g.quadraticCurveTo(-r * 0.8, r * 0.2, -r * 1.32, -r * 0.2); g.fill();
  }
  g.restore();
};
// What they put on for singing. `k` goes from 0 to 1 while it comes down from above.
const flower = (x, y, r, color, heart = '#f2c14e') => {
  g.fillStyle = color; for (let i = 0; i < 5; i++) oval(x + Math.cos(i * TAU / 5 - 1.57) * r * 0.62, y + Math.sin(i * TAU / 5 - 1.57) * r * 0.62, r * 0.5);
  g.fillStyle = heart; oval(x, y, r * 0.36);
};
const leaf = (x, y, r, a) => { g.fillStyle = '#4f8a5b'; oval(x, y, r, r * 0.42, a); };
const drawShawl = (b, wear, k) => {        // khustka: wraps the head, tied under the chin
  const r = b.r, high = wear === 'tall';
  const [base, edge, main, other] = { red: ['#bf2f38', '#8a1f2a', '#f6efe2', '#f2c14e'], blue: ['#2a437a', '#16264a', '#c8492f', '#e0923c'], tall: ['#50617f', '#2d3b56', '#b8452f', '#d98b3a'] }[wear];
  g.save(); g.translate(b.x, b.y - (1 - k) * r * 1.5); g.globalAlpha = clamp(k * 1.6, 0, 1);
  g.fillStyle = edge;                       // the two ends and the knot
  for (const s of [-1, 1]) { g.beginPath(); g.moveTo(0, r * 0.95); g.quadraticCurveTo(s * r * 0.3, r * 0.95, s * r * 0.62, r * 1.5); g.quadraticCurveTo(s * r * 0.3, r * 1.62, s * r * 0.08, r * 1.5); g.closePath(); g.fill(); }
  const dx = b.tx * r * 0.2, dy = r * 0.1 + b.ty * r * 0.08, up = high ? 2.08 : 1.2;
  const face = () => {                      // the opening; a tall hat shows in it above the forehead
    if (!high) return g.ellipse(dx, dy, r * 0.76, r * 0.8, 0, 0, TAU);
    g.moveTo(dx - r * 0.76, dy); g.bezierCurveTo(dx - r * 0.74, dy + r * 0.55, dx - r * 0.42, dy + r * 0.8, dx, dy + r * 0.8); g.bezierCurveTo(dx + r * 0.42, dy + r * 0.8, dx + r * 0.74, dy + r * 0.55, dx + r * 0.76, dy);
    g.bezierCurveTo(dx + r * 0.78, -r * 0.8, dx * 0.6 + r * 0.6, -r * 1.86, dx * 0.6, -r * 1.86); g.bezierCurveTo(dx * 0.6 - r * 0.6, -r * 1.86, dx - r * 0.78, -r * 0.8, dx - r * 0.76, dy); g.closePath();
  };
  if (high) {
    g.save(); g.beginPath(); face(); g.clip();
    g.fillStyle = '#1b2742'; g.fillRect(-r * 1.2, -r * 2, r * 2.4, r * 1.56);
    g.translate(dx * 0.8, 0); g.fillStyle = '#cdd8ea'; g.beginPath(); g.moveTo(-r * 0.62, -r * 0.44); g.lineTo(-r * 0.5, -r * 1.2); g.lineTo(-r * 0.6, -r * 1.74); g.quadraticCurveTo(0, -r * 1.94, r * 0.6, -r * 1.74); g.lineTo(r * 0.5, -r * 1.2); g.lineTo(r * 0.62, -r * 0.44); g.fill();
    for (let i = -4; i <= 4; i++) line('#8796b6', Math.max(0.8, r * 0.04), [i * r * 0.1, -r * 1.24], [i * r * 0.13, -r * 1.76]);
    for (let i = 0; i < 4; i++) { const y = -r * (0.68 + i * 0.16); line('#8796b6', Math.max(0.8, r * 0.045), [-r * 0.55, y], [-r * 0.1, y + r * (i % 2 ? 0.05 : 0.1)], [r * 0.55, y - r * 0.03]); }
    line('#4a3a44', r * 0.15, [-r * 0.66, -r * 0.5], [0, -r * 0.44], [r * 0.66, -r * 0.5]);
    g.restore();
  }
  g.beginPath(); g.moveTo(0, -r * up);
  g.bezierCurveTo(r * 0.85, -r * up, r * 1.2, -r * (up - 0.7), r * 1.12, r * 0.15); g.bezierCurveTo(r * 1.05, r * 0.7, r * 0.45, r * 1.08, 0, r * 1.1);
  g.bezierCurveTo(-r * 0.45, r * 1.08, -r * 1.05, r * 0.7, -r * 1.12, r * 0.15); g.bezierCurveTo(-r * 1.2, -r * (up - 0.7), -r * 0.85, -r * up, 0, -r * up); g.closePath();
  face(); g.fillStyle = base; g.fill('evenodd');
  g.save(); g.clip('evenodd');
  for (const [a, size, d] of [[-1.57, 0.2, 1], [-2.25, 0.16, 0.98], [-0.89, 0.16, 0.98], [-2.9, 0.18, 0.96], [-0.24, 0.18, 0.96], [2.6, 0.14, 0.95], [0.54, 0.14, 0.95]]) {
    const x = Math.cos(a) * r * d, y = Math.sin(a) * r * d * (high && a < 0 ? 1.95 : 1);
    leaf(x - r * 0.15, y + r * 0.1, r * 0.13, a); leaf(x + r * 0.15, y + r * 0.1, r * 0.13, -a); flower(x, y, r * size, size > 0.17 ? main : other, size > 0.17 ? '#f2c14e' : main);
  }
  g.restore();
  g.beginPath(); face(); g.strokeStyle = edge; g.lineWidth = Math.max(1, r * 0.06); g.stroke();
  g.fillStyle = base; oval(0, r * 1.02, r * 0.17, r * 0.14);
  g.restore();
};
const drawKuchma = (b, k) => {              // tall lambskin hat with a red top
  const r = b.r;
  g.save(); g.translate(b.x + b.tx * r * 0.06, b.y - r * 0.55 - (1 - k) * r * 1.5); g.rotate((b.seed % 1 - 0.5) * 0.14); g.globalAlpha = clamp(k * 1.6, 0, 1);
  g.fillStyle = '#b8323a'; oval(r * 0.05, -r * 0.92, r * 0.55, r * 0.26);
  g.fillStyle = '#4a4650'; g.beginPath(); g.moveTo(-r * 0.86, r * 0.1); g.quadraticCurveTo(-r * 0.86, -r * 0.85, -r * 0.55, -r * 0.88); g.quadraticCurveTo(0, -r * 0.7, r * 0.62, -r * 0.88); g.quadraticCurveTo(r * 0.88, -r * 0.8, r * 0.86, r * 0.1); g.quadraticCurveTo(0, r * 0.3, -r * 0.86, r * 0.1); g.fill();
  g.strokeStyle = '#6b6672'; g.lineWidth = Math.max(0.8, r * 0.045); g.lineCap = 'round';
  for (let y = 0; y < 4; y++) for (let x = -3; x <= 3; x++) { const px = r * (x * 0.23 + (y % 2) * 0.1 - 0.05), py = r * (0.06 - y * 0.21 + 0.1 * (1 - (x / 3) ** 2)); g.beginPath(); g.arc(px, py, r * 0.075, x + y, x + y + 4.2); g.stroke(); }
  g.restore();
};
const drawStar = (x, y, r, turn, stick) => { // eight points; on a stick it becomes a caroler's star, red and gold with a candle inside
  const glow = g.createRadialGradient(x, y, 0, x, y, r * 2.6);
  glow.addColorStop(0, 'rgba(255,214,110,.5)'); glow.addColorStop(1, 'rgba(255,214,110,0)');
  g.fillStyle = glow; oval(x, y, r * 2.6);
  g.save(); g.translate(x, y); g.rotate(turn);
  for (const [color, out, shift] of [['#e59a2c', 0.8, Math.PI / 4], ['#ffd866', 1, 0]]) {
    g.fillStyle = color; g.beginPath();
    for (let i = 0; i < 8; i++) { const a = i * Math.PI / 4 + shift - 1.57, d = i % 2 ? r * 0.36 : r * out; g.lineTo(Math.cos(a) * d, Math.sin(a) * d); }
    g.closePath(); g.fill();
  }
  if (stick) {
    g.globalAlpha *= stick;
    for (let i = 0; i < 8; i++) for (const s of [-1, 1]) {
      const a = i * Math.PI / 4 - 1.57, b = a + s * Math.PI / 8;
      g.fillStyle = s < 0 ? '#f6a02d' : '#c93d26'; g.beginPath(); g.moveTo(0, 0); g.lineTo(Math.cos(b) * r * 0.44, Math.sin(b) * r * 0.44); g.lineTo(Math.cos(a) * r * 1.1, Math.sin(a) * r * 1.1); g.fill();
    }
    g.fillStyle = '#dc5a22'; oval(0, 0, r * 0.42); g.strokeStyle = '#f6b04a'; g.lineWidth = Math.max(0.8, r * 0.06); g.beginPath(); g.arc(0, 0, r * 0.34, 0, TAU); g.stroke();
    line('#fff3cf', Math.max(1, r * 0.1), [0, r * 0.02], [0, r * 0.2]); g.fillStyle = '#ffe27a'; oval(0, -r * 0.12, r * 0.07, r * 0.13);
  }
  g.restore();
};
// The stars are always up there; the singers borrow the nearest ones and bring them back.
const stars = Array.from({ length: 12 }, (_, i) => ({ x: 0, y: 0, r: 4.2 + i % 4 * 0.8, p: i * 2.4, lit: 1 }));
const placeStars = () => {
  const head = document.querySelector('header').getBoundingClientRect(), low = H * HORIZON * (W < 900 ? 0.76 : 0.66), short = H <= 520;
  const text = short ? [0, 390] : [W / 2 - 290, W / 2 + 290], m = moonAt();
  let k = 0;
  const f = n => { const v = Math.sin(++k * n) * 43758.5; return v - Math.floor(v); };   // the same sky every time
  stars.forEach((s, i) => {
    s.off = true;            // stays hidden if there is no room for it
    for (let tries = 0; tries < 60; tries++) {
      s.x = (i + 0.15 + f(12.9) * 0.7) / stars.length * W; s.y = 16 + f(7.8) * (low - 16);
      if (tries > 30) s.x = 12 + f(3.7) * (W - 24);
      if (s.y > head.top - 12 && s.y < head.bottom + 14 && s.x > text[0] && s.x < text[1]) continue;
      if (Math.hypot(s.x - m.x, s.y - m.y) < m.size * 0.75 + 12 || stars.some((o, n) => n < i && !o.off && Math.hypot(o.x - s.x, o.y - s.y) < 30)) continue;
      s.off = false; break;
    }
  });
};
const drawSky = () => {
  if (moonlit > 0) {
    const m = moonAt(), glow = g.createRadialGradient(m.x, m.y, 0, m.x, m.y, m.size * 1.5);
    glow.addColorStop(0, `rgba(255,246,214,${0.42 * smooth(moonlit)})`); glow.addColorStop(1, 'rgba(255,246,214,0)');
    g.fillStyle = glow; oval(m.x, m.y, m.size * 1.5);
  }
  for (const s of stars) {
    const away = carol?.singers.some(o => o.from === s && o.root.act?.hand);
    s.lit = away ? 0 : Math.min(1, s.lit + 0.03);
    if (!s.lit || s.off) continue;
    const called = carol && carol.t < carol.sky + 1 && carol.singers.some(o => o.from === s) ? smooth(carol.t / 2) : 0;   // about to be taken: shine brighter
    g.globalAlpha = s.lit * (0.8 + (calm ? 0 : 0.2 * Math.sin(time * 1.7 + s.p)));
    drawStar(s.x, s.y, s.r + called * 2.5 + Math.max(0, s.hot ?? 0) * 3, 0, 0);
  }
  for (const p of sparks) {
    const shown = clamp(Math.min(p.t * 9, (p.len - p.t) * 1.3), 0, 1);
    if (p.glow) {
      const glow = g.createRadialGradient(p.x, p.y, 0, p.x, p.y, p.r);
      glow.addColorStop(0, p.color); glow.addColorStop(1, p.color + '00');
      g.globalAlpha = shown * 0.4; g.fillStyle = glow; oval(p.x, p.y, p.r); continue;
    }
    g.globalAlpha = shown * (calm ? 0.9 : 0.8 + 0.2 * Math.sin(p.t * 24 + p.r * 9)); g.fillStyle = p.color; oval(p.x, p.y, p.r);
    if (!calm) line(p.color, p.r * 0.9, [p.x, p.y], [p.x - p.vx * 0.1, p.y - p.vy * 0.1]);
  }
  g.globalAlpha = 1;
  if (scene?.star) drawStreak(scene.star);
};
// A shooting star. Its path stays clear of the title and the moon. With reduced motion it only lights up and fades.
const FLY = [0.35, 1.25];   // when it starts, and how long it is on its way
const streak = () => {
  const s = stage.getBoundingClientRect(), text = [...document.querySelectorAll('header > *')].map(e => { const r = document.createRange(); r.selectNodeContents(e); return r.getBoundingClientRect(); }), low = Math.max(...text.map(r => r.bottom - s.top)) + 14, m = moonAt();
  const clear = ([x, y, tx, ty]) => Array.from({ length: 13 }, (_, i) => [x + (tx - x) * i / 12, y + (ty - y) * i / 12]).every(([x, y]) =>
    Math.hypot(x - m.x, y - m.y) > m.size * 0.6 + 14 && text.every(r => x < r.left - s.left - 14 || x > r.right - s.left + 14 || y < r.top - s.top - 10 || y > r.bottom - s.top + 10));
  const paths = (W < H ? [] : [[0.96, 0.05, 0.7, 0.32], [0.97, 0.05, 0.78, 0.3], [0.97, 0.06, 0.86, 0.32]]).map(([a, b, c, d]) => [W * a, H * b, W * c, H * d]);
  const path = paths.find(clear) ?? [W * 0.95, low, W * 0.42, Math.max(low + 30, Math.min(low + H * 0.17, H * 0.4))];
  return { path, x: path[0], y: path[1], t: 0 };
};
const fly = (s, dt) => {
  s.t += dt;
  const [x, y, tx, ty] = s.path, u = calm ? 0.5 : clamp((s.t - FLY[0]) / FLY[1], 0, 1);
  s.x = x + (tx - x) * u; s.y = y + (ty - y) * u;
};
const drawStreak = ({ path: [x, y, tx, ty], t }) => {
  const at = k => [x + (tx - x) * k, y + (ty - y) * k], u = (t - FLY[0]) / FLY[1];
  if (calm) { const e = between(t, 0.2, 3.4, 0.9); if (e) { g.globalAlpha = e; drawStar(...at(0.5), 8, 0, 0); g.globalAlpha = 1; } return; }
  if (u < 0 || u > 1.5) return;
  const fade = smooth((1.5 - u) / 0.5) * smooth(u / 0.1);
  for (let i = 30; i >= 0; i--) {
    const k = u - i * 0.013, w = 1 - i / 31;
    if (k < 0 || k > 1) continue;
    g.globalAlpha = fade * w ** 1.7; g.fillStyle = i < 4 ? '#fffdf0' : '#ffe7a0'; oval(...at(k), 0.5 + 2.7 * w);
  }
  if (u < 1) { g.globalAlpha = fade; drawStar(...at(u), 6, t * 4, 0); }
  g.globalAlpha = 1;
};
const drawCarolStar = act => {
  const { star: s, hand } = act, { x: fx, y: fy } = s.from, tilt = act.side * 0.12 + act.sway * 0.1, reach = hand.r * 1.05, u = s.fly;
  const topX = hand.x + Math.sin(tilt) * reach, topY = hand.y - Math.cos(tilt) * reach, stick = smooth((u - 0.85) / 0.15);
  const at = u => ({ x: fx + (topX - fx) * u + Math.sin(u * Math.PI) * act.side * 40, y: fy + (topY - fy) * u });
  if (stick) {
    g.save(); g.globalAlpha = stick; line('#7a5a45', Math.max(2, hand.r * 0.08), [hand.x - Math.sin(tilt) * hand.r * 0.25, hand.y + hand.r * 0.25], [topX, topY]);
    ['#3f7fd0', '#f2c14e', '#d2453f'].forEach((c, i) => { const w = calm ? 0 : Math.sin(time * 2.4 + i) * 2; line(c, Math.max(1.5, hand.r * 0.06), [topX, topY + hand.r * 0.3], [topX + (i - 1) * hand.r * 0.14 + w, topY + hand.r * (0.8 - (i % 2) * 0.12)]); });
    g.restore();
  } else if (!calm && u > 0) { g.fillStyle = '#ffd866'; for (let i = 1; i < 7; i++) { const q = at(Math.max(0, u - i * 0.035)); g.globalAlpha = 0.5 - i * 0.07; oval(q.x, q.y, 3.4 - i * 0.4); } g.globalAlpha = 1; }
  const p = at(u); drawStar(p.x, p.y, s.from.r + 2 + (hand.r * 0.5 - s.from.r - 2) * u, tilt + (1 - u) * 2.5, stick);
};
const drawNote = n => {
  g.save(); g.globalAlpha = clamp(Math.min(n.t * 4, (2.2 - n.t) * 1.5), 0, 1); g.translate(n.x, n.y); g.rotate(Math.sin(n.p + n.t * 3) * 0.15);
  g.fillStyle = '#ffe08a'; oval(0, 0, 4.4, 3.3, -0.35); line('#ffe08a', 1.8, [3.7, -1], [3.7, -15]);
  if (n.two) { g.fillStyle = '#ffe08a'; oval(11, -2, 4.4, 3.3, -0.35); line('#ffe08a', 1.8, [14.7, -3], [14.7, -17]); line('#ffe08a', 3.4, [3.7, -15], [14.7, -17]); }
  else line('#ffe08a', 2, [3.7, -15], [8.5, -10], [8, -6]);
  g.restore();
};
const drawStack = c => {
  const n = c.length, head = c[n - 1], look = head.look, act = c[0].act;
  if (n > 1 && look) drawArms(c, 'back');
  c.forEach((b, i) => { drawBall(b); if (look && i < n - 1) drawButtons(b, look); });
  if (!look) return;
  if (n > 2) drawNeck(head, look);
  const k = act?.dress ?? 0, shawl = act?.wear !== 'kuchma';
  if (k && shawl) drawShawl(head, act.wear, k);
  drawFace(head, look, act);
  if (k < 1) {              // the everyday hat makes room for the festive one
    g.save(); g.globalAlpha = 1 - k;
    drawHat(head, look, n > 1 ? clamp((head.x - c[n - 2].x) / head.r, -0.5, 0.5) : 0, act?.kind === 'tip' ? act.e : act?.kind === 'gale' ? act.e * (0.2 + (calm ? 0 : 0.09 * Math.sin(act.t * 13 + head.seed))) : k);
    g.restore();
  }
  if (k && !shawl) drawKuchma(head, k);
  if (act?.kind === 'dizzy') for (let i = 0; i < 3; i++) {   // little stars go round the head
    const a = i / 3 * TAU + (calm ? 0 : act.t * 3.4);
    g.globalAlpha = act.e; drawStar(head.x + Math.cos(a) * head.r * 1.35, head.y - head.r * 0.95 + Math.sin(a) * head.r * 0.3, Math.max(2.6, head.r * 0.17), 0, 0); g.globalAlpha = 1;
  }
};
const drawHeart = (x, y, s) => {
  g.beginPath(); g.moveTo(x, y + s); g.bezierCurveTo(x - s * 1.7, y - s * 0.2, x - s * 0.8, y - s * 1.3, x, y - s * 0.4);
  g.bezierCurveTo(x + s * 0.8, y - s * 1.3, x + s * 1.7, y - s * 0.2, x, y + s); g.fill();
};
let bubbles = [];
const drawSpeech = c => {
  const act = c[0].act, head = c[c.length - 1];
  const shown = act?.sayE ?? act?.e;
  if (!act?.say || shown <= 0) return;
  g.font = act.soft ? 'italic ' + FONT : FONT; g.textAlign = 'center'; g.textBaseline = 'middle';
  const w = Math.max(48, g.measureText(act.say).width + 24), flat = w / 2 - 22;   // flat: how far from the middle the tail may start
  const tipX = head.x - act.dir * head.r * 0.3;
  let y = Math.max(22, head.y - head.r * 2.3 - 20);
  const at = side => clamp(tipX - side * Math.min(w * 0.35, flat), w / 2 + 6, W - w / 2 - 6);
  const hides = x => balls.some(b => b.look && !b.kid && b !== head && Math.abs(b.x - x) < w / 2 + b.r * 0.7 && Math.abs(b.y - y) < 15 + b.r * 0.7);
  if (head.told?.say !== act.say) head.told = { say: act.say, side: hides(at(act.dir)) && !hides(at(-act.dir)) ? -act.dir : act.dir };   // rather not over a taller neighbour's face
  const x = at(head.told.side);
  while (y > 50 && bubbles.some(o => Math.abs(o.x - x) < (o.w + w) / 2 + 4 && Math.abs(o.y - y) < 36)) y -= 12;   // keep bubbles apart
  bubbles.push({ x, y, w });
  g.globalAlpha = shown * (act.soft ? 0.78 : 1);   // whispered
  g.fillStyle = '#f4f3ef';
  const tail = clamp(tipX, x - flat, x + flat), tip = clamp(tipX, tail - 12, tail + 12);
  g.beginPath(); g.roundRect(x - w / 2, y - 15, w, 30, 13);
  g.moveTo(tail + 7, y + 14); g.lineTo(tip, y + 24); g.lineTo(tail - 7, y + 14); g.closePath(); g.fill();   // same path, so no seam
  g.fillStyle = '#1f2123'; g.fillText(act.say, x, y + 1);
  g.globalAlpha = 1;
};

const drawFlake = (x, y, shown) => {       // a big one, worth catching
  g.save(); g.globalAlpha = shown; g.translate(x, y); g.rotate(calm ? 0 : time);
  for (let i = 0; i < 3; i++) { g.rotate(Math.PI / 3); line('#f4f6fa', 1.5, [-6, 0], [6, 0]); for (const s of [-1, 1]) line('#f4f6fa', 1.1, [s * 5.4, -2], [s * 3.4, 0], [s * 5.4, 2]); }
  g.restore();
};
const drawSplat = ({ x, y, r, t, edge, drops, drips }) => {   // snow on the inside of the screen: sticks, slides, melts
  const slide = calm ? 0 : smooth((t - 0.4) / 2.2) * r * 0.45, k = r * (calm ? 1 : 0.6 + 0.4 * smooth(t / 0.12)), melt = calm ? 0.3 : smooth(t / 2);
  g.save(); g.globalAlpha = (calm ? smooth(t / 0.4) : 1) * smooth((2.6 - t) / 1); g.translate(x, y + slide);
  g.fillStyle = '#e6ebf2'; for (const [a, b, q] of drops) oval(a * k, b * k - slide * 0.6, q * k);
  const mid = ([a, b], [c, d]) => [(a + c) / 2 * k, (b + d) / 2 * k];
  g.beginPath(); g.moveTo(...mid(edge.at(-1), edge[0]));
  edge.forEach((p, i) => g.quadraticCurveTo(p[0] * k * 1.15, p[1] * k * 1.15, ...mid(p, edge[(i + 1) % edge.length]))); g.closePath();
  for (const [a, long, w] of drips) { g.roundRect((a - w) * k, 0, w * 2 * k, k * (0.6 + melt * long), w * k); g.moveTo((a + w * 1.5) * k, k * (0.55 + melt * long)); g.ellipse(a * k, k * (0.55 + melt * long), w * 1.5 * k, w * 1.7 * k, 0, 0, TAU); }
  g.fillStyle = '#dfe5ee'; g.fill(); g.clip();
  g.fillStyle = '#f5f6f7'; oval(-k * 0.05, -k * 0.07, k * 0.6, k * 0.56);
  g.fillStyle = grain; g.fillRect(-r * 1.4, -r * 1.4, r * 2.8, r * 3.4);
  g.restore();
};
const drawFlakes = () => {
  g.fillStyle = '#e4e5e4';
  for (const k of flakes) {
    g.globalAlpha = 0.25 + k.z * 0.6;
    oval(k.x, k.y, 2.5 * k.z, 1.7 * k.z, k.a);
  }
  g.globalAlpha = 1;
};
const FRONT = ['hug', 'clap', 'work', 'scared', 'throw', 'laugh', 'groan', 'nose', 'yawn', 'recite', 'think', 'pat', 'hips', 'point', 'seek', 'visor', 'whisper', 'ear', 'giggle', 'wish', 'link', 'cold', 'sneeze', 'gale', 'dizzy'];   // hands in front of the body
const draw = () => {
  g.clearRect(0, 0, W, H);
  drawSky();
  drawFlakes();
  drawLedge();
  const roots = balls.filter(b => !b.on && b !== held).sort((a, b) => !!a.carry - !!b.carry);
  if (held) roots.push(held);
  for (const b of roots) if (b.act?.kind === 'hug' || b.act?.big) drawArms(chain(b), 'under');
  for (const b of roots) drawStack(chain(b));
  for (const b of roots) if (FRONT.includes(b.act?.kind) || b.act?.big) drawArms(chain(b), 'front');
  if (carol) for (const s of carol.singers) if (s.root.act?.kind === 'sing' && s.root.act.hand) drawCarolStar(s.root.act);
  for (const { act } of roots) if (act?.hand && act.kind === 'throw' && act.ball) drawBall({ ...act.hand, r: act.ball, a: 0, seed: 3 });
    else if (act?.hand && act.kind === 'flake') drawFlake(act.hand.x + act.dir * 4, act.hand.y - 7 - (calm ? 0 : Math.max(0, 1 - act.t / 1.2) * 60), act.e);
  for (const s of shots) if (!s.glass) drawBall(s);
  g.fillStyle = '#e8606a';
  for (const k of hearts) if (k.t > 0) { g.globalAlpha = clamp((1.8 - k.t) * 1.5, 0, 1); drawHeart(k.x + Math.sin(k.p + k.t * 3) * 6, k.y, k.s); }
  g.globalAlpha = 1;
  for (const n of hum) drawNote(n);
  bubbles = [];
  for (const b of roots) drawSpeech(chain(b));
  if (snap) {
    g.setLineDash([5, 6]); g.strokeStyle = '#f2c14e'; g.lineWidth = 2;
    g.beginPath(); g.arc(snap.x, slotY(snap, held), held.r + 3, 0, TAU); g.stroke(); g.setLineDash([]);
  }
  g.fillStyle = '#f2f1ed';
  for (const p of bits) { g.globalAlpha = clamp(p.t * 2.5, 0, 1); oval(p.x, p.y, p.r); }
  g.globalAlpha = 1;
  for (const s of shots) if (s.glass) drawBall(s);
  for (const s of splats) drawSplat(s);
};

// The village, its sky and the moon come from a painting by Olya Haydamaka, see art/.
const HORIZON = 0.46;       // how far down the page the village stands
const village = new Image(), moon = new Image();
const moonAt = () => {
  const head = document.querySelector('header').getBoundingClientRect(), size = clamp(H * 0.15, 48, 130);
  if (H <= 520) return { x: W * 0.45, y: H * 0.2, size };
  return W < 900 ? { x: W * 0.2, y: Math.min(head.bottom + 12 + size * 0.5, H * HORIZON - size * 0.8), size: size * 0.8 } : { x: W * 0.17, y: H * 0.19, size };
};
const drawBack = () => {
  const x = fit($('back')), sky = x.createLinearGradient(0, 0, 0, H);
  sky.addColorStop(0, '#1d3a76'); sky.addColorStop(HORIZON, '#3f6096'); sky.addColorStop(1, '#141f38');
  x.fillStyle = sky; x.fillRect(0, 0, W, H);
  if (village.naturalWidth) {   // fills the page; on a narrow one the huts in the middle stay in sight
    const w = village.naturalWidth, tall = village.naturalHeight, land = tall * 0.47, y = H * HORIZON;
    const s = Math.max(W / w, y / land, (H - y) / (tall - land)), focus = W < w * s * 0.6 ? 0.61 : 0.5;
    x.drawImage(village, clamp(W / 2 - focus * w * s, W - w * s, 0), y - land * s, w * s, tall * s);
  }
  const m = moonAt(), glow = x.createRadialGradient(m.x, m.y, 0, m.x, m.y, m.size * 1.6);
  glow.addColorStop(0, 'rgba(214,226,250,.2)'); glow.addColorStop(1, 'rgba(214,226,250,0)');
  x.fillStyle = glow; x.fillRect(0, 0, W, H);
  if (moon.naturalWidth) { const w = m.size * moon.naturalWidth / moon.naturalHeight; x.drawImage(moon, m.x - w / 2, m.y - m.size / 2, w, m.size); }
};
for (const [image, file] of [[village, 'village'], [moon, 'moon']]) {
  image.onload = () => {     // both appear together, over the blurred preview from the page itself; without the village the preview stays
    if (!village.complete || !moon.complete || !village.naturalWidth) return;
    if (W) drawBack();
    stage.classList.add('drawn');
    setTimeout(() => $('dusk')?.remove(), 1500);
  };
  image.onerror = image.onload; image.src = `art/${file}.webp`;
}
const fit = c => {
  const q = Math.min(2, devicePixelRatio || 1), x = c.getContext('2d');
  c.width = Math.round(W * q); c.height = Math.round(H * q); x.setTransform(q, 0, 0, q, 0, 0);
  return x;
};

// ---- Layout, saving and loading -------------------------------------------
const layout = () => {
  const oldL = L, oldSpan = R - L, old = h, s = stage.getBoundingClientRect(), r = card.getBoundingClientRect();
  if (!s.width || (W === s.width && H === s.height && L === r.left && R === r.right && top === r.top)) return;
  const flipped = W > 0 && (W > H) !== (s.width > s.height) && matchMedia('(pointer: coarse)').matches;
  W = s.width; H = s.height; L = r.left; R = r.right; top = r.top;
  h = new Float32Array(Math.max(2, Math.floor((R - L) / CELL)));
  if (old.length) {
    abandon(); stopScene(); quit(); splats = []; thread = null;
    for (let i = 0; i < h.length; i++) h[i] = old[Math.floor(i / h.length * old.length)];
    pairs.clear();
    const size = new Map();
    for (const b of balls) {
      if (b.was && Math.abs(b.r - b.was.to) < 0.01) b.r = b.was.from;   // turned back: as big as before
      size.set(b, b.r);
      b.x = L + ((b.carry?.home.x ?? b.trip?.to ?? b.x) - oldL) / oldSpan * (R - L); b.r = Math.min(b.r, maxR()); b.carry = b.trip = null;
    }
    fitIn(); settle();
    for (const b of balls) b.was = b.r < size.get(b) ? { from: size.get(b), to: b.r } : null;
  }
  fit(cv); drawBack(); placeStars();
  if (flipped && time - tilted > 10) { tilted = time; stir('balance', 3.8, shuffled(T.tilted).slice(0, 2)); }
};
const fitIn = () => {       // after the page has changed its shape nobody may stand inside a neighbour, or they push each other off the ledge
  const roots = balls.filter(b => !b.on && b !== held && !b.fell && b.x > L && b.x < R).sort((a, b) => a.x - b.x), wide = b => Math.max(...chain(b).map(o => o.r));
  const k = (R - L - 8) / roots.reduce((sum, b) => sum + 2 * wide(b), 0);
  if (k < 1) for (const root of roots) for (const b of chain(root)) b.r *= k;
  const push = (list, side) => list.forEach((b, i) => {
    const edge = i ? list[i - 1].x + side * touching(wide(list[i - 1]), wide(b)) : side > 0 ? L + wide(b) + 2 : R - wide(b) - 2;
    b.x = side > 0 ? Math.max(b.x, edge) : Math.min(b.x, edge);
  });
  push(roots, 1); push([...roots].reverse(), -1);
};
const settle = () => {      // put every stack straight onto the snow
  for (const root of balls) if (!root.on && root !== held) for (const b of chain(root)) {
    b.vx = b.vy = 0;
    if (b.on) { b.x = b.on.x; b.y = slotY(b.on, b); } else b.y = restY(b.x, b.r);
  }
};
const save = () => ({
  v: 4, last: [lastLook, lastHat],
  h: Array.from(h, v => Math.round(v * 10) / 10), fall, lang, sound, turn, told, wept, skill, recent, played, greeted, at: Date.now(),
  b: balls.map(b => [((b.carry?.home.x ?? b.trip?.to ?? b.x) - L) / (R - L), b.r, b.hat, b.seed, balls.indexOf(b.on), b.look]),
});
const load = d => {
  if (!Array.isArray(d?.h) || !Array.isArray(d.b) || !d.h.length) return false;
  for (let i = 0; i < h.length; i++) h[i] = clamp(+d.h[Math.floor(i / h.length * d.h.length)] || 0, 0, DEEP + 24);
  balls = d.b.slice(0, MAX_BALLS).map(([x, r, hat, seed]) => makeBall(L + x * (R - L), 0, clamp(+r || 10, 5, maxR()), hat, seed));
  d.b.forEach(([, , , , on], i) => { if (balls[i] && balls[on] && on !== i && !balls[on].kid) { balls[i].on = balls[on]; balls[on].kid = balls[i]; } });
  balls.forEach((b, i) => {
    const look = d.b[i][5];
    if (look) { b.look = {}; for (const f in FEATURES) b.look[f] = clamp((look[f] ?? (f === 'talk' ? Math.floor(Math.random() * KINDS.length) : f === 'name' ? choose(FEATURES.name, [...balls.map(o => o.look?.name), ...d.b.map(o => o[5]?.name)], null) : 0)) | 0, 0, FEATURES[f] - 1); }
    if (!d.v && b.hat === 4) b.hat = HATS;   // older saves had four hats, and 4 meant none
    if (!(d.v > 3) && loose(b)) b.look = b.hat = null;   // and there may be faces without a body in them
  });
  [lastLook, lastHat] = d.last ?? [null, null];
  if (d.v > 2 && FALL[d.fall]) fall = d.fall;   // older saves only remember the old default
  turn = d.turn | 0;
  skill = [0, 1, 2].includes(d.skill) ? d.skill : 3; greeted = d.greeted | 0;
  told = Array.isArray(d.told) ? d.told.filter(t => typeof t === 'string').slice(-50) : [];
  wept = Number.isInteger(d.wept) ? clamp(d.wept, 0, turn) : turn;
  recent = Array.isArray(d.recent) ? d.recent.filter(Number.isInteger).slice(-Math.floor(T.jokes.length * 0.5)) : [];
  played = Array.isArray(d.played) ? d.played.filter(k => k in SCENES).slice(-4) : [];
  fitIn(); settle();
  if (!balls.length) cast();   // nobody lives here any more
  return true;
};
const store = () => { try { localStorage.setItem(KEY, JSON.stringify(save())); } catch {} };
const fresh = () => {       // smooth snow and somebody on it
  for (let i = 0; i < h.length; i++) {
    const x = i * CELL, edge = Math.min(i, h.length - i) * CELL;
    h[i] = 25 + 5 * Math.sin(x * 0.012 + 1) + 3 * Math.sin(x * 0.031) + 10 * Math.exp(-edge / 60);
  }
  cast();
};
const cast = () => {        // two snowmen and a ball to begin with
  const m = maxR(), w = R - L;
  const build = (x, sizes) => sizes.map(k => makeBall(x, 0, m * k)).map((b, i, all) => {
    if (i) { b.on = all[i - 1]; all[i - 1].kid = b; }
    return b;
  });
  balls = [makeBall(L + w * 0.2, 0, m * 0.42)];
  for (const [x, sizes] of [[L + w * 0.8, [0.62, 0.46, 0.34]], [L + w * 0.8 - m * 1.6, [0.54, 0.42, 0.32]]]) {
    const man = build(x, sizes); balls.push(...man);
    man[2].hat = newHat(); man[2].look = newLook();
  }
  settle();
};

const speak = to => {        // switch the whole page to another language
  lang = WORDS[to] ? to : 'uk'; T = WORDS[lang];
  document.documentElement.lang = lang;
  document.title = $('title').textContent = T.title;
  for (const e of document.querySelectorAll('[data-t]')) e.textContent = T.ui[e.dataset.t].replaceAll(' —', '\u00a0—');   // no line starts with a dash
  T.ui.credit.split(/\{\w+\}/).forEach((text, i) => $('credit-' + i).textContent = text);
  cv.setAttribute('aria-label', T.ui.scene);
  $('lang-' + lang).checked = true;
  $('fall').setAttribute('aria-label', T.ui.snowfall);
  for (const id of ['sound', 'share', 'clear']) { $(id).setAttribute('aria-label', T.ui[id]); $(id).title = T.ui[id]; }
  untell();
  silence(); met.clear(); recent = [];   // nobody finishes a sentence in the old language
};
const silence = () => { quit(); stopCarol(); stopPoem(); stopScene(); scare = thread = promise = null; remarks = []; byes = []; pairs.clear(); };

// ---- Input ----------------------------------------------------------------
const hit = (x, y) => {
  let found = null, best = Infinity;   // the one whose middle is nearest for its size
  for (const b of balls) { const d = Math.hypot(x - b.x, y - b.y); if (d < Math.max(b.r, mouse.touch ? 24 : 16) && d / b.r < best) { best = d / b.r; found = b; } }
  return found;
};
const onSnow = (x, y) => x > L + 4 && x < R - 4 && y > surf(x) - 16 && y < top + 12;
const track = e => {
  const s = stage.getBoundingClientRect();
  mouse.x = e.clientX - s.left; mouse.y = e.clientY - s.top; mouse.seen = true; mouse.at = time;
  mouse.touch = e.pointerType !== 'mouse'; mouse.rest = Infinity;
};
const inControls = e => e.target.closest('button, fieldset, select, a');
const slip = () => mouse.touch ? 12 : 5, brief = () => mouse.touch ? 0.6 : 0.35;   // how far and how long a pointer may stay on a ball and still only tap it; a finger is never quite still
const grab = () => {         // only now is the ball in the hand: a mere tap takes nobody out of a song or a talk
  const { b } = press, c = chain(b);
  if (!balls.includes(b)) { press = null; return; }
  press.body = b.on && c[0]; press.tall = tall(c);
  detach(b);
  b.thrown = b.fell = b.flying = false; b.trip = null;
  held = b;
};
const tap = b => {           // on the head: the next hat; on the belly: it tickles
  const c = chain(b), head = c.at(-1);
  c[0].stay = Math.max(c[0].stay, time + 8);
  if (b !== head) { if (head.look) tickle(b); return; }
  if (!b.on && !b.look) return;
  if (carol?.singers.some(s => s.root === c[0])) { if (!calm && c[0].ground) c[0].hop = 1; return; }   // dressed for the song
  b.hat = ((b.hat ?? HATS) + 1) % (HATS + 1); puff(b.x, b.y - b.r, 8, 80);
  if (skill === 2) skill = 3;
  if (showing()) return;
  const near = nearest(b), other = near && chain(near).at(-1);
  if (other && b.hat < HATS && other.hat === b.hat && Math.abs(near.x - b.x) < 420 && time - twinned > 25) { twinned = time; const mine = Math.random() < 0.6; remark(mine ? b : other, T.twins[mine ? 0 : 1], 0, 'talk', mine ? other : b); return; }
  remark(b, b.hat === HATS ? T.bareHead : phrase(b, 'newHat'));
  if (b.hat < HATS && Math.random() < 0.5) notes(nearest(b), 'hat', 2);
};
const sorry = near => { if (!showing() && time - mourned > 75 && !remarks.some(r => r.say)) { mourned = time; remark(near, pick(T.child.named), 0.5); } };   // for a ball that is no more
const release = () => {
  if (!press) return;
  const { b, body, said } = press, click = press.far < slip() && performance.now() - press.t < brief() * 1000;
  if (!held) { press = null; if (click && balls.includes(b)) { alone = Math.max(alone, 20); tap(b); store(); } return; }
  const p = candidate(b), before = press.tall, dressed = b.hat !== null;
  if (press.fresh) {
    if (click) { held = press = snap = null; crumble(b); return store(); }   // only a tap on the snow: no crumbs left lying about
    if (!skill) { skill = 1; lesson = 8; }
    if (press.fan && press.step < 3 && b.r > maxR() * 0.72 && !showing()) remark(press.fan, T.child.grow[2], 0.2, 'talk', b);   // rolled so quickly that there was no time for words
  }
  alone = Math.max(alone, 20);
  b.stay = time + 8;         // stays where it was put for a while
  b.thrown = !p && !click && !b.ground && loose(b) && Math.hypot(b.vx, b.vy) > THROW;
  b.flying = !p && !click && !!b.kid && !!chain(b).at(-1).look && (restY(b.x, b.r) - b.y > 50 || Math.hypot(b.vx, b.vy) > THROW);
  if (b.flying) remark(b, pick(T.tossed));
  else if (!p && !click && b.kid && chain(b).at(-1).look && b.x > L && b.x < R && Math.abs(mouse.x - press.sx) > 80) notes(b, 'carried', 0.4);
  if (p) { attach(b, p); if (skill < 2 && !click) { skill = 2; lesson = 20; } }
  else if (click) b.vx = b.vy = 0;
  held = press = snap = null;
  const c = chain(b);
  if (body && c[0] !== body && !b.kid) body.bare = time + 2.8;   // the old body gets a new face, but not in the same moment
  if (p && said && b.look && !b.kid && (c[0] === body || (c.length > 2 && dressed))) {   // a head has a body again
    remarks = remarks.filter(r => r.say !== T.headless.friend);
    if (!showing()) remark(b, body && c[0] !== body && tall(c) > before * 1.04 ? T.headless.taller : pick(T.headless.back), 0.2);
  }
  if (click) tap(b);
  store();
};
stage.addEventListener('pointerdown', e => {
  lull = rnd(...LULL);
  if (e.button || press || inControls(e)) return;
  track(e);
  const { x, y } = mouse;
  let b = hit(x, y), made = false;
  if (!b) {
    if (!onSnow(x, y)) { strum = { id: e.pointerId, last: starAt(x, y) }; if (strum.last) ring(strum.last); return; }   // the sky: a finger may slide from star to star
    if (balls.length >= MAX_BALLS) {   // full: the smallest ball lying about makes room
      const least = balls.filter(o => loose(o) && !o.work).sort((a, b) => a.r - b.r)[0];
      if (!least) return;
      crumble(least);
    }
    b = makeBall(x, 0, 7); b.y = restY(x, 7); made = true;
    balls.push(b); gather(b, 4); puff(x, surf(x), 5, 50);
  }
  press = { id: e.pointerId, b, dx: b.x - x, dy: b.y - y, sx: x, sy: y, far: 0, t: performance.now(), at: time, fresh: made };
  const root = chain(b)[0];
  if (made || root.thrown || root.flying || root.fell) grab();   // whatever is in the air is caught at once
  try { stage.setPointerCapture(e.pointerId); } catch {}
  e.preventDefault();
});
stage.addEventListener('pointermove', e => {
  if (press && e.pointerId !== press.id) return;
  track(e); whirl();
  const star = !press && !inControls(e) && !hit(mouse.x, mouse.y) && starAt(mouse.x, mouse.y);
  if (strum?.id === e.pointerId) { if (star && star !== strum.last) ring(star); strum.last = star; }
  if (press) {
    press.far = Math.max(press.far, Math.hypot(mouse.x - press.sx, mouse.y - press.sy));
    if (!held && press.far >= slip()) grab();
  }
  stage.style.cursor = press ? 'grabbing' : !inControls(e) && (hit(mouse.x, mouse.y) || onSnow(mouse.x, mouse.y)) ? 'grab' : star ? 'pointer' : '';
});
stage.addEventListener('pointerleave', () => { if (!press) mouse.seen = false; });
for (const t of ['pointerup', 'pointercancel', 'lostpointercapture']) stage.addEventListener(t, e => { 
  if (e.pointerType !== 'mouse') mouse.rest = time + 2.5;
  if (strum?.id === e.pointerId) strum = null;
  if (e.pointerId !== press?.id) return;
  if (t !== 'pointerup') {   // the system took the finger away: let go, don't throw
    if (!held) { press = null; return; }
    held.vx = held.vy = 0;
  }
  release();
});
stage.addEventListener('contextmenu', e => {
  if (inControls(e)) return;
  e.preventDefault();
  if (e.pointerType === 'touch' || press) return;
  track(e);
  const b = hit(mouse.x, mouse.y);
  if (!b) return;
  const mine = !b.on && !b.kid && !b.look, near = mine && nearest(b);
  crumble(b); store();
  if (near) sorry(near);
});
let resting = 0;             // only a mouse that stays on the button frightens them, not one passing by
const spare = () => { clearTimeout(resting); if (scare) scare.on = false; };
$('clear').addEventListener('pointerenter', e => { if (e.pointerType === 'mouse') { clearTimeout(resting); resting = setTimeout(frighten, 150); } });
$('clear').addEventListener('pointerleave', spare);
$('clear').addEventListener('focus', () => { if ($('clear').matches(':focus-visible')) frighten(); });
$('clear').addEventListener('blur', spare);
let tapped = false, armed = 0;   // a finger has no hover, so the first tap only frightens them, and the second one within a few seconds clears the snow
$('clear').addEventListener('pointerdown', e => { tapped = e.pointerType !== 'mouse'; });
$('clear').addEventListener('click', () => {
  if (tapped && balls.length && !armed) {
    frighten(); tell(T.ui.again, false, $('clear'));
    armed = setTimeout(() => { armed = 0; spare(); untell(); }, 4000);
    return;
  }
  if (armed) untell();
  clearTimeout(armed); armed = 0;
  clearTimeout(resting); scare = null; release(); for (const b of [...balls]) crumble(b); store();
});
const mute = on => { sound = on; $('sound').setAttribute('aria-pressed', on); if (on) unlock(); else { hush(); fade(chimes); chimes = null; } };
$('sound').addEventListener('click', () => {
  mute(!sound); store();
  const b = $('sound').getBoundingClientRect(), s = stage.getBoundingClientRect(), at = { x: b.x + b.width / 2 - s.x, y: b.y - s.y }, far = c => Math.abs(c[0].x - at.x);
  const busy = c => !!c[0].act?.say && c.at(-1) !== reply?.head, who = showing() ? null : snowmen().filter(c => !c[0].trip && !c[0].work).sort((a, b) => busy(a) - busy(b) || far(a) - far(b))[0]?.[0];   // the nearest one who is not talking answers
  remarks = remarks.filter(r => r !== reply); reply = null;
  if (sound && !carol) scale(who ? undefined : 0.05);
  if (!who) return;
  notice = { o: at, t: 1 };
  reply = Object.assign(sound ? remark(who, pick(T.sound.on), 0, 'recite') : remark(who, pick(T.sound.off), 0, 'whisper'), { over: true, soft: !sound });
  if (!sound) breath = Math.max(breath, 7);   // and then it is really quiet for a while
});
let telling = 0;
const tell = (text, ok, at = $('share')) => {     // a bubble right above a button
  const b = at.getBoundingClientRect(), s = stage.getBoundingClientRect(), right = Math.max(12, s.right - b.right - 14), t = $('told');
  t.textContent = ''; void t.offsetWidth; t.textContent = text;   // emptied first, so that it pops up again
  t.style.right = right + 'px'; t.style.maxWidth = s.width - right - 12 + 'px'; t.style.bottom = s.bottom - b.top + 14 + 'px';
  t.style.setProperty('--tail', s.right - b.right + b.width / 2 - 9 - right + 'px');
  $('share').classList.toggle('ok', ok);
  clearTimeout(telling); telling = setTimeout(untell, 4500);
};
const untell = () => { $('told').textContent = ''; $('share').classList.remove('ok'); };
$('share').addEventListener('click', async () => {     // phones have a share sheet, elsewhere the link is copied
  stir('cheer', 3.6, T.photo.map(pick), { look: b => b });   // everybody looks straight at the player, as for a photo
  const url = document.querySelector('link[rel=canonical]').href;
  if (navigator.share && matchMedia('(pointer: coarse)').matches) try { return await navigator.share({ title: T.title, text: T.ui.lead, url }); } catch (e) { if (e.name === 'AbortError') return; }
  try { await navigator.clipboard.writeText(url); tell(T.ui.copied, true); } catch { tell(url.replace(/^https:\/\/|\/$/g, ''), false); }
});
for (const t of ['pointerup', 'click', 'keydown']) addEventListener(t, unlock);
document.addEventListener('visibilitychange', () => { if (document.hidden) ear?.suspend?.()?.catch(() => {}); else if (ear) unlock(); });
const showFall = () => { $('fall-' + fall).checked = true; $('fall').value = fall; };
for (const r of [$('fall'), ...document.querySelectorAll('[name=fall]')]) r.addEventListener('change', () => {   // phones have the list, the others the buttons
  const was = fall;
  fall = +r.value; showFall(); store(); weather(was);
});
for (const r of document.querySelectorAll('[name=lang]')) r.addEventListener('change', () => {
  speak(r.value); store();
  const men = snowmen();
  if (men.length) { const b = pick(men)[0]; remark(b, phrase(b, 'hello')); }
});

// ---- Main loop ------------------------------------------------------------
let last = 0, debt = 0;
const frame = now => {
  requestAnimationFrame(frame);
  const dt = clamp((now - last) / 1000, 0, 0.05); last = now;
  time += dt; debt += dt;
  if (press && !held && time - press.at > brief()) grab();   // pressed for a while
  for (; debt >= 1 / 120; debt -= 1 / 120) step(1 / 120);
  snap = held && candidate(held, 110);
  try { socialize(dt); festive(dt); } catch (e) { broken ||= scene?.kind === 'midnight'; silence(); setTimeout(() => { throw e; }); }   // if a conversation goes wrong, the game goes on
  snowfall(dt); relax(); draw();
};
const start = d => {
  let saved = d?.b ? d : null;
  if (!saved) try { saved = JSON.parse(localStorage.getItem(KEY)); } catch {}
  speak(saved?.lang);
  sound = saved?.sound !== false; $('sound').setAttribute('aria-pressed', sound);
  layout();
  let ok = false;
  try { ok = load(saved); } catch {}     // a broken save is no reason not to play
  if (!ok) { fresh(); skill = 0; }
  else if (Date.now() - saved.at > AWAY && snowmen().length) { const b = pick(snowmen())[0]; remark(b, pick(T.child.back), 2.2, 'wave', chain(b).at(-1)); noticed = 0; }   // somebody is back
  showFall();
  snowfall(0);
  const ro = new ResizeObserver(layout); ro.observe(stage); ro.observe(card); ro.observe(document.querySelector('header'));   // the header grows when its font arrives
  const keep = () => { if (!document.hidden) store(); };   // a forgotten tab must not overwrite what happened in another one
  document.addEventListener('visibilitychange', () => { if (document.hidden) store(); });
  addEventListener('pagehide', keep);
  setInterval(keep, 10000);
  setInterval(keepLit, 5000); stage.addEventListener('pointerup', keepLit);
  requestAnimationFrame(t => { last = t; frame(t); stage.classList.add('on'); $('tools').inert = false; $('wait').remove(); });
};
const hot = window.claude?.hot;
hot?.snapshot?.(save);
if (hot?.ready) hot.ready(start); else start(hot?.data ?? {});
}
