// Draws the book's mermaid diagrams.
//
// Every diagram is drawn in mermaid's default theme, whatever the book's theme is. The book's
// stylesheet, custom.css, puts each diagram on a light ground. So the fills that a diagram
// sets for its own nodes read the same in every theme.
//
// The font is the book's body font. It is set here, and not in the page's CSS, so that mermaid
// measures a label in the font that it is drawn in.
mermaid.initialize({
    startOnLoad: true,
    theme: 'default',
    fontFamily: '"Open Sans", sans-serif',
});
